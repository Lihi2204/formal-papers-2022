module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, "List-decodable Codes for Single-deletion
Single-substitution with List-size Two", arXiv:2201.02013 (v1), https://arxiv.org/abs/2201.02013.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_02013.Cases56
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.Ring

/-!
# Song–Cai–Nguyen List-Decodable Codes: List-Decodability, Redundancy Bound, and Theorem 1

This module completes the formalization of Wentu Song, Kui Cai, and Tuan Thanh Nguyen,
*List-decodable Codes for Single-deletion Single-substitution with List-size Two*
(`arXiv:2201.02013v1`), establishing list-decodability with list size $2$, the pigeonhole
cardinality bound, Theorem 1, and an explicit $n = 7$ Case (iv) collision witness.

## Main declarations

* `Papers.arxiv_2201_02013.songCaiNguyenCode_listDecodable`: every code
  $\mathscr{C}_n(c_0, c_1, c_2)$ is list-decodable for single-deletion and single-substitution with
  list size $2$.
* `Papers.arxiv_2201_02013.exists_songCaiNguyenCode_card_lower_bound`: for any block length
  $n \ge 2$, there exist $(c_0, c_1, c_2) \in \mathbb{Z}_4 \times \mathbb{Z}_{2n} \times
  \mathbb{Z}_{2n^2}$ such that $2^n - 2 \le 16 n^3 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$,
  $0 < \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$, and
  $2^n \le 16 n^3 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$.
* `Papers.arxiv_2201_02013.songCaiNguyen_mainTheorem`: **Theorem 1** (Section III): for any
  $n \ge 2$, there exists $(c_0, c_1, c_2) \in \mathbb{Z}_4 \times \mathbb{Z}_{2n} \times
  \mathbb{Z}_{2n^2}$ such that $\mathscr{C}_n(c_0, c_1, c_2)$ is nonempty, has redundancy
  $n - \log_2 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert \le 3 \log_2 n + 4$, and is
  list-decodable for single-deletion and single-substitution with list size $2$.
* `Papers.arxiv_2201_02013.case4_collision_witness`: explicit $n = 7$ collision witness in
  $\mathscr{C}_7(3, 12, 37)$ realizing Case (iv) ($d_1 < e_1 \le d_2$ and $d_1 \le e_2 < d_2$)
  with list size $2$.

## Source correspondence

* Compiled TeX source of `arXiv:2201.02013v1`
  (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`):
  * Section III, Theorem 1 (lines 271–357):
    `Papers.arxiv_2201_02013.songCaiNguyenCode_listDecodable`,
    `Papers.arxiv_2201_02013.exists_songCaiNguyenCode_card_lower_bound`,
    `Papers.arxiv_2201_02013.songCaiNguyen_mainTheorem`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02013

open TauCeti

/-! ### List-decodability with list size 2 -/

private lemma ncard_le_two_of_no_three {α : Type*} [Finite α] (s : Set α)
    (h : ∀ x₁ ∈ s, ∀ x₂ ∈ s, ∀ x₃ ∈ s, x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ = x₃) :
    s.ncard ≤ 2 := by
  by_cases hne : s.Nonempty
  · obtain ⟨x₁, hx₁⟩ := hne
    rw [← Set.ncard_sdiff_singleton_add_one hx₁ (Set.toFinite s)]
    suffices (s \ {x₁}).ncard ≤ 1 by omega
    rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro x₂ x₃ hx₂ hx₃
    rw [Set.mem_sdiff, Set.mem_singleton_iff] at hx₂ hx₃
    exact h x₁ hx₁ x₂ hx₂.1 x₃ hx₃.1 (Ne.symm hx₂.2) (Ne.symm hx₃.2)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
    exact Nat.zero_le 2

private lemma mainLemma_symm_or {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hne : x ≠ x') (hE : delSub x d₁ e₁ = delSub x' d₂ e₂) :
    ((d₁ < e₁ ∧ e₁ ≤ d₂) ∧ (d₁ ≤ e₂ ∧ e₂ < d₂)) ∨
    ((d₂ < e₂ ∧ e₂ ≤ d₁) ∧ (d₂ ≤ e₁ ∧ e₁ < d₁)) := by
  rcases le_total d₁ d₂ with hd | hd
  · exact Or.inl (songCaiNguyen_mainLemma hx hx' hne₁ hne₂ hne hd hE)
  · exact Or.inr (songCaiNguyen_mainLemma hx' hx hne₂ hne₁ hne.symm hd hE.symm)

/-- Every Song–Cai–Nguyen code $\mathscr{C}_n(c_0, c_1, c_2)$ is list-decodable for single-deletion
and single-substitution with list size $2$. -/
theorem songCaiNguyenCode_listDecodable (n : ℕ)
    (c₀ : ZMod 4) (c₁ : ZMod (2 * n)) (c₂ : ZMod (2 * n ^ 2)) :
    IsListDecodableDelSub (songCaiNguyenCode n c₀ c₁ c₂) 1 1 2 := by
  intro y
  refine ncard_le_two_of_no_three _ fun x₁ hx₁ x₂ hx₂ x₃ hx₃ hne12 hne13 ↦ ?_
  by_contra hne23
  rcases hx₁ with ⟨hc₁, hy₁⟩
  rcases hx₂ with ⟨hc₂, hy₂⟩
  rcases hx₃ with ⟨hc₃, hy₃⟩
  obtain ⟨d₁, e₁, hne_de1, rfl, _⟩ := remark1_delSub_of_mem_delSubBall
    (ne_zero_of_mem_songCaiNguyenCode hc₁) (ne_one_of_mem_songCaiNguyenCode hc₁) hy₁
  obtain ⟨d₂, e₂, hne_de2, hy₂_eq, _⟩ := remark1_delSub_of_mem_delSubBall
    (ne_zero_of_mem_songCaiNguyenCode hc₂) (ne_one_of_mem_songCaiNguyenCode hc₂) hy₂
  obtain ⟨d₃, e₃, hne_de3, hy₃_eq, _⟩ := remark1_delSub_of_mem_delSubBall
    (ne_zero_of_mem_songCaiNguyenCode hc₃) (ne_one_of_mem_songCaiNguyenCode hc₃) hy₃
  rcases mainLemma_symm_or hc₁ hc₂ hne_de1 hne_de2 hne12 hy₂_eq with
    ⟨⟨hd1e1, he1d2⟩, ⟨hd1e2, he2d2⟩⟩ | ⟨⟨hd2e2, he2d1⟩, ⟨hd2e1, he1d1⟩⟩
  · rcases le_total d₃ d₁ with hd31 | hd13
    · obtain ⟨_, ⟨_, he1d1⟩⟩ :=
        songCaiNguyen_mainLemma hc₃ hc₁ hne_de3 hne_de1 (Ne.symm hne13) hd31 hy₃_eq.symm
      exact absurd (hd1e1.trans he1d1) (lt_irrefl _)
    · rcases le_total d₃ d₂ with hd32 | hd23
      · obtain ⟨_, ⟨_, he3d3⟩⟩ :=
          songCaiNguyen_mainLemma hc₁ hc₃ hne_de1 hne_de3 hne13 hd13 hy₃_eq
        obtain ⟨⟨hd3e3, _⟩, _⟩ :=
          songCaiNguyen_mainLemma hc₃ hc₂ hne_de3 hne_de2 (Ne.symm hne23) hd32
            (hy₃_eq.symm.trans hy₂_eq)
        exact absurd (hd3e3.trans he3d3) (lt_irrefl _)
      · obtain ⟨⟨hd2e2, _⟩, _⟩ :=
          songCaiNguyen_mainLemma hc₂ hc₃ hne_de2 hne_de3 hne23 hd23 (hy₂_eq.symm.trans hy₃_eq)
        exact absurd (hd2e2.trans he2d2) (lt_irrefl _)
  · rcases le_total d₃ d₂ with hd32 | hd23
    · obtain ⟨_, ⟨_, he2d2⟩⟩ :=
        songCaiNguyen_mainLemma hc₃ hc₂ hne_de3 hne_de2 (Ne.symm hne23) hd32
          (hy₃_eq.symm.trans hy₂_eq)
      exact absurd (hd2e2.trans he2d2) (lt_irrefl _)
    · rcases le_total d₃ d₁ with hd31 | hd13
      · obtain ⟨_, ⟨_, he3d3⟩⟩ :=
          songCaiNguyen_mainLemma hc₂ hc₃ hne_de2 hne_de3 hne23 hd23 (hy₂_eq.symm.trans hy₃_eq)
        obtain ⟨⟨hd3e3, _⟩, _⟩ :=
          songCaiNguyen_mainLemma hc₃ hc₁ hne_de3 hne_de1 (Ne.symm hne13) hd31 hy₃_eq.symm
        exact absurd (hd3e3.trans he3d3) (lt_irrefl _)
      · obtain ⟨⟨hd1e1, _⟩, _⟩ :=
          songCaiNguyen_mainLemma hc₁ hc₃ hne_de1 hne_de3 hne13 hd13 hy₃_eq
        exact absurd (hd1e1.trans he1d1) (lt_irrefl _)

/-! ### Pigeonhole code-size bound and Theorem 1 (`\label{main-thm}`) -/

private lemma exists_card_le_mul_fiber {α β : Type*} [Fintype β]
    [Nonempty β] [DecidableEq β] (s : Finset α) (f : α → β) :
    ∃ b : β, s.card ≤ Fintype.card β * (s.filter (fun a ↦ f a = b)).card := by
  by_contra h
  push Not at h
  have hlt : ∀ b : β, Fintype.card β * (s.filter (fun a ↦ f a = b)).card + 1 ≤ s.card :=
    fun b ↦ h b
  have hsum :
      (∑ b : β, (Fintype.card β * (s.filter (fun a ↦ f a = b)).card + 1)) ≤
        ∑ _ : β, s.card :=
    Finset.sum_le_sum fun b _ ↦ hlt b
  have hfib : (∑ b : β, (s.filter (fun a ↦ f a = b)).card) = s.card :=
    (Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hfib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr inferInstance
  omega

private lemma pow_two_le_mul_of_sub_two_le {n M : ℕ} (hn : 2 ≤ n)
    (hsub : 2 ^ n - 2 ≤ 16 * n ^ 3 * M) :
    0 < M ∧ 2 ^ n ≤ 16 * n ^ 3 * M := by
  have h4 : 4 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hM : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    rw [hM0, mul_zero] at hsub
    omega
  refine ⟨hM, ?_⟩
  rcases lt_or_ge n 4 with hn4 | hn4
  · have hn23 : n = 2 ∨ n = 3 := by omega
    rcases hn23 with rfl | rfl
    · calc 2 ^ 2 = 4 := by decide
        _ ≤ 16 * 2 ^ 3 * 1 := by decide
        _ ≤ 16 * 2 ^ 3 * M := Nat.mul_le_mul_left _ hM
    · calc 2 ^ 3 = 8 := by decide
        _ ≤ 16 * 3 ^ 3 * 1 := by decide
        _ ≤ 16 * 3 ^ 3 * M := Nat.mul_le_mul_left _ hM
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn4
    have hpow : 2 ^ (4 + k) = 16 * 2 ^ k := by
      rw [pow_add]
      rfl
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [hpow] at hsub ⊢
    have hmul_assoc : 16 * (4 + k) ^ 3 * M = 16 * ((4 + k) ^ 3 * M) := by ring
    rw [hmul_assoc] at hsub ⊢
    generalize 2 ^ k = q at hk_pos hsub ⊢
    have hq_le : q ≤ (4 + k) ^ 3 * M := by omega
    exact Nat.mul_le_mul_left 16 hq_le

/-- Pigeonhole cardinality bound (Section III, lines 308–312): for every $n \ge 2$, there exists
$(c_0, c_1, c_2) \in \mathbb{Z}_4 \times \mathbb{Z}_{2n} \times \mathbb{Z}_{2n^2}$ such that
$2^n - 2 \le 16 n^3 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$,
$0 < \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$, and
$2^n \le 16 n^3 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert$. -/
theorem exists_songCaiNguyenCode_card_lower_bound {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c₀ : ZMod 4) (c₁ : ZMod (2 * n)) (c₂ : ZMod (2 * n ^ 2)),
      2 ^ n - 2 ≤ 16 * n ^ 3 * (songCaiNguyenCode n c₀ c₁ c₂).ncard ∧
      0 < (songCaiNguyenCode n c₀ c₁ c₂).ncard ∧
      2 ^ n ≤ 16 * n ^ 3 * (songCaiNguyenCode n c₀ c₁ c₂).ncard := by
  have hnz1 : NeZero (2 * n) := ⟨by omega⟩
  have hnz2 : NeZero (2 * n ^ 2) := ⟨by positivity⟩
  let s : Finset (Fin n → ZMod 2) :=
    (Finset.univ.erase (Function.const _ 0)).erase (Function.const _ 1)
  let f : (Fin n → ZMod 2) → ZMod 4 × ZMod (2 * n) × ZMod (2 * n ^ 2) :=
    fun x ↦ ((hammingNorm x : ZMod 4), (vtSyndrome 1 x : ZMod (2 * n)),
      (vtSyndrome 2 x : ZMod (2 * n ^ 2)))
  obtain ⟨⟨c₀, c₁, c₂⟩, hfib⟩ := exists_card_le_mul_fiber s f
  have hne01 : Function.const (Fin n) (1 : ZMod 2) ≠ Function.const (Fin n) 0 := by
    intro h
    have h0 : (1 : ZMod 2) = 0 := congrFun h ⟨0, by omega⟩
    revert h0
    decide
  have hmem1 : Function.const (Fin n) (1 : ZMod 2) ∈
      Finset.univ.erase (Function.const (Fin n) 0) :=
    Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ _⟩
  have hscard : s.card = 2 ^ n - 2 := by
    rw [Finset.card_erase_of_mem hmem1, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    omega
  have hbcard :
      Fintype.card (ZMod 4 × ZMod (2 * n) × ZMod (2 * n ^ 2)) = 16 * n ^ 3 := by
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]
    ring
  have hset :
      ((s.filter (fun x ↦ f x = (c₀, c₁, c₂)) : Finset (Fin n → ZMod 2)) :
        Set (Fin n → ZMod 2)) =
        songCaiNguyenCode n c₀ c₁ c₂ := by
    ext x
    dsimp only [s, f]
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Prod.mk.injEq, mem_songCaiNguyenCode_iff]
    tauto
  have hncard :
      (s.filter (fun x ↦ f x = (c₀, c₁, c₂))).card =
        (songCaiNguyenCode n c₀ c₁ c₂).ncard := by
    rw [← Set.ncard_coe_finset, hset]
  rw [hscard, hbcard, hncard] at hfib
  obtain ⟨hpos, hpow⟩ := pow_two_le_mul_of_sub_two_le hn hfib
  exact ⟨c₀, c₁, c₂, hfib, hpos, hpow⟩

/-- **Theorem 1 (`\label{main-thm}`, `arXiv:2201.02013v1`, lines 271–277)**:
For every block length $n \ge 2$, there exists $(c_0, c_1, c_2) \in \mathbb{Z}_4 \times
\mathbb{Z}_{2n} \times \mathbb{Z}_{2n^2}$ such that the code $\mathscr{C}_n(c_0, c_1, c_2)$ is
nonempty, has redundancy $n - \log_2 \lvert \mathscr{C}_n(c_0, c_1, c_2) \rvert \le
3 \log_2 n + 4$, and is list-decodable from single-deletion and single-substitution with
list size $2$. -/
theorem songCaiNguyen_mainTheorem {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c₀ : ZMod 4) (c₁ : ZMod (2 * n)) (c₂ : ZMod (2 * n ^ 2)),
      0 < (songCaiNguyenCode n c₀ c₁ c₂).ncard ∧
      (n : ℝ) - Real.logb 2 ((songCaiNguyenCode n c₀ c₁ c₂).ncard : ℝ) ≤
        3 * Real.logb 2 (n : ℝ) + 4 ∧
      IsListDecodableDelSub (songCaiNguyenCode n c₀ c₁ c₂) 1 1 2 := by
  obtain ⟨c₀, c₁, c₂, _, hpos, hpow⟩ := exists_songCaiNguyenCode_card_lower_bound hn
  refine ⟨c₀, c₁, c₂, hpos, ?_, songCaiNguyenCode_listDecodable n c₀ c₁ c₂⟩
  set M : ℕ := (songCaiNguyenCode n c₀ c₁ c₂).ncard
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hpos
  have hpowR : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ 4 * (n : ℝ) ^ 3 * (M : ℝ) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) ≤ ((16 * n ^ 3 * M : ℕ) : ℝ) := by
      exact_mod_cast hpow
    push_cast at hcast
    linarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpowR
  have hlhs : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hrhs :
      Real.logb 2 ((2 : ℝ) ^ 4 * (n : ℝ) ^ 3 * (M : ℝ)) =
        4 + 3 * Real.logb 2 (n : ℝ) + Real.logb 2 (M : ℝ) := by
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    ring
  linarith

/-! ### Explicit $n = 7$ Case (iv) collision witness -/

/-- Explicit $n = 7$ collision witness in $\mathscr{C}_7(3, 12, 37)$: the distinct codewords
$x = (0, 1, 1, 0, 0, 0, 1)$ and $x' = (1, 0, 0, 0, 1, 1, 0)$ share the $(1, 1)$ error word
$E(x, 0, 5) = E(x', 6, 1) = (1, 1, 0, 0, 1, 1)$ with $0 < 5 \le 6$ and $0 \le 1 < 6$,
demonstrating Case (iv) and sharpness of list size $2$. -/
theorem case4_collision_witness :
    let x : Fin 7 → ZMod 2 := ![0, 1, 1, 0, 0, 0, 1]
    let x' : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 1, 1, 0]
    x ∈ songCaiNguyenCode 7 3 12 37 ∧
      x' ∈ songCaiNguyenCode 7 3 12 37 ∧
      x ≠ x' ∧
      delSub x 0 5 = delSub x' 6 1 := by
  intro x x'
  refine ⟨?_, ?_, ?_, by decide⟩
  · refine ⟨?_, ?_, by decide, by decide, by decide⟩
    · intro h
      have h1 : x 1 = 0 := congrFun h 1
      revert h1
      decide
    · intro h
      have h0 : x 0 = 1 := congrFun h 0
      revert h0
      decide
  · refine ⟨?_, ?_, by decide, by decide, by decide⟩
    · intro h
      have h0 : x' 0 = 0 := congrFun h 0
      revert h0
      decide
    · intro h
      have h1 : x' 1 = 1 := congrFun h 1
      revert h1
      decide
  · intro h
    have h0 : x 0 = x' 0 := congrFun h 0
    revert h0
    decide

end Papers.arxiv_2201_02013
