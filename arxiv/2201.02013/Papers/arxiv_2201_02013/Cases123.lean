module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, "List-decodable Codes for Single-deletion
Single-substitution with List-size Two", arXiv:2201.02013 (v1), https://arxiv.org/abs/2201.02013.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_02013.Defs

import Mathlib.Tactic.Ring

/-!
# Song–Cai–Nguyen List-Decodable Codes: Section IV-A–C (Cases (i), (ii), and (iii))

This module formalizes the universal tail-weight-difference bounds, piecewise tail-weight
formulas, sign-block claims (Claims 1–3), and codeword equality theorems for Cases (i), (ii),
and (iii) in Section IV of Wentu Song, Kui Cai, and Tuan Thanh Nguyen, *List-decodable Codes
for Single-deletion Single-substitution with List-size Two* (`arXiv:2201.02013v1`).

## Main declarations

* `Papers.arxiv_2201_02013.tailWeightDiff_zero_and_abs_le_two`: universal vanishing
  $u_0(x, x') = 0$ and uniform bound $\lvert u_i(x, x') \rvert \le 2$ whenever
  $E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \le d_2$, $d_1 \neq e_1$, $d_2 \neq e_2$, and
  $\mathrm{wt}(x) \equiv \mathrm{wt}(x') \pmod{4}$.
* `Papers.arxiv_2201_02013.case1_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim1_case1`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case1`: exact five-interval
  tail-weight-difference formula, Claim 1 ($\lvert u_i \rvert \le 1$ and constant sign on the two
  blocks split at $p_1 = \max\{e_1, e_2\} + 1$), and $x = x'$ in Case (i)
  ($e_1 < d_1$ and $e_2 < d_1$).
* `Papers.arxiv_2201_02013.case2_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim2_case2`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case2`: exact five-interval
  tail-weight-difference formula, Claim 2 ($\lvert u_i \rvert \le 2$ and constant sign on two
  blocks), and $x = x'$ in Case (ii) ($e_1 < d_1 \le e_2 < d_2$ or $e_2 < d_1 < e_1 \le d_2$).
* `Papers.arxiv_2201_02013.case3_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim3_case3`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case3`: exact five-interval
  tail-weight-difference formula, Claim 3 ($\lvert u_i \rvert \le 2$ and global constant sign),
  and $x = x'$ in Case (iii) ($e_1 < d_1 \le d_2 < e_2$ or $e_2 < d_1 \le d_2 < e_1$).

## Source correspondence

* Compiled TeX source of `arXiv:2201.02013v1`
  (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`):
  * Section IV-A (Equation (9), Claim 1, lines 439–573):
    `Papers.arxiv_2201_02013.case1_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim1_case1`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case1`.
  * Section IV-B (Equation (12), Claim 2, lines 620–725):
    `Papers.arxiv_2201_02013.case2_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim2_case2`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case2`.
  * Section IV-C (Equation (14), Claim 3, lines 774–874):
    `Papers.arxiv_2201_02013.case3_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim3_case3`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case3`.

## Formalization notes

* In Claims 1–2, the source takes $p_0 = 1$ ($1$-based), omitting $u_1 = \mathrm{wt}(x) -
  \mathrm{wt}(x') = 0$, and in lines 567, 719, and 869 writes $< n^j$ / $< 2n^j$ over all $n$
  summands (which holds with equality at $j = 1$). Both are resolved via $u_0 = 0$; see
  `README.md#formalization-notes` and `Papers/arxiv_2201_02013/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02013

open TauCeti

/-! ### Universal tail-weight bounds and flipped-coordinate relations -/

private lemma zmod2_val_eq_zero_or_one : ∀ a : ZMod 2, (a.val : ℤ) = 0 ∨ (a.val : ℤ) = 1 := by
  decide

/-- Universal vanishing $u_0(x, x') = 0$ and uniform bound $\lvert u_i(x, x') \rvert \le 2$
whenever $E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \le d_2$, $d_1 \neq e_1$, $d_2 \neq e_2$,
and $\mathrm{wt}(x) \equiv \mathrm{wt}(x') \pmod{4}$. -/
theorem tailWeightDiff_zero_and_abs_le_two {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4)) :
    tailWeightDiff x x' ⟨0, Nat.succ_pos m⟩ = 0 ∧
      ∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  refine ⟨?_, fun i ↦ ?_⟩
  · have h0d : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≤ d₁ := Fin.zero_le d₁
    have h0e1 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≤ e₁ := Fin.zero_le e₁
    have h0e2 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≤ e₂ := Fin.zero_le e₂
    rw [h1 _ h0d]
    simp only [h0e1, h0e2, ↓reduceIte, sub_self, zero_mul]
  · rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs <;>
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc <;>
      rcases zmod2_val_eq_zero_or_one (x i) with hx | hx
    all_goals
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        split_ifs <;> rw [abs_le] <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs, hc, hx]
          split_ifs <;> rw [abs_le] <;> omega
        · rw [h3 i hd2i, hs]
          split_ifs <;> rw [abs_le] <;> omega

/-- Coordinate relation at outer indices $k < d_1$ or $d_2 < k$ when $d_1 \le d_2$ and
$E(x, d_1, e_1) = E(x', d_2, e_2)$. -/
theorem flipAt_eq_of_delSub_eq_outer {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    {k : Fin (m + 1)} (hk : k < d₁ ∨ d₂ < k) :
    flipAt x e₁ k = flipAt x' e₂ k := by
  rcases hk with hk1 | hk2
  · have hk_lt : k.val < m := lt_of_lt_of_le (Fin.lt_def.mp hk1) (Nat.lt_succ_iff.mp d₁.isLt)
    let j : Fin m := ⟨k.val, hk_lt⟩
    have hj1 : d₁.succAbove j = k := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hk1]
      exact Fin.ext rfl
    have hj2 : d₂.succAbove j = k := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (hk1.trans_le hd)]
      exact Fin.ext rfl
    have hj := congrFun hE j
    simpa only [delSub_apply, Fin.deleteIdx_succ, hj1, hj2] using hj
  · have hk_pos : 0 < k.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hk2)
    have hk_lt : k.val - 1 < m := by omega
    let j : Fin m := ⟨k.val - 1, hk_lt⟩
    have hle2 : d₂ ≤ j.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; have := Fin.lt_def.mp hk2; omega)
    have hj1 : d₁.succAbove j = k := by
      rw [Fin.succAbove_of_le_castSucc _ _ (hd.trans hle2)]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hj2 : d₂.succAbove j = k := by
      rw [Fin.succAbove_of_le_castSucc _ _ hle2]
      exact Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hj := congrFun hE j
    simpa only [delSub_apply, Fin.deleteIdx_succ, hj1, hj2] using hj

/-- Coordinate relation across the shifted middle region $d_1 \le j < d_2$ when $d_1 \le d_2$
and $E(x, d_1, e_1) = E(x', d_2, e_2)$. -/
theorem flipAt_eq_of_delSub_eq_mid {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (j : Fin m) (hj1 : d₁ ≤ j.castSucc) (hj2 : j.castSucc < d₂) :
    flipAt x e₁ j.succ = flipAt x' e₂ j.castSucc := by
  have h1 : d₁.succAbove j = j.succ := Fin.succAbove_of_le_castSucc _ _ hj1
  have h2 : d₂.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt _ _ hj2
  have hj := congrFun hE j
  simpa only [delSub_apply, Fin.deleteIdx_succ, h1, h2] using hj

/-- Integer difference $x_k - x'_k$ when $x_k + 1 = x'_k$ and $x_k = x'_{e_2}$. -/
theorem int_sub_eq_two_mul_sub_one {a b s : ZMod 2} (hab : a + 1 = b) (has : a = s) :
    (a.val : ℤ) - (b.val : ℤ) = 2 * (s.val : ℤ) - 1 := by
  subst has
  subst hab
  have h01 : ∀ z : ZMod 2, ((z + 1 : ZMod 2).val : ℤ) = 1 - (z.val : ℤ) := by decide
  rw [h01 a]
  ring

/-- Integer difference $x_k - x'_k$ when $x_k = x'_k + 1$ and $x'_k = x'_{e_2}$. -/
theorem int_sub_eq_neg_two_mul_sub_one {a b s : ZMod 2} (hab : a = b + 1) (hbs : b = s) :
    (a.val : ℤ) - (b.val : ℤ) = -(2 * (s.val : ℤ) - 1) := by
  subst hbs
  subst hab
  have h01 : ∀ z : ZMod 2, ((z + 1 : ZMod 2).val : ℤ) = 1 - (z.val : ℤ) := by decide
  rw [h01 b]
  ring

/-- Reduction helper proving $x = x'$ in $\mathscr{C}_n(c_0, c_1, c_2)$ from a two-block
sign-block witness after passing to $n = m + 1$. -/
theorem eq_of_songCaiNguyenCode_of_case_witness {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hw : ∀ (m : ℕ) (hn : n = m + 1),
      let y : Fin (m + 1) → ZMod 2 := cast (congrArg (fun k ↦ Fin k → ZMod 2) hn) x
      let y' : Fin (m + 1) → ZMod 2 := cast (congrArg (fun k ↦ Fin k → ZMod 2) hn) x'
      (hammingNorm y : ZMod 4) = (hammingNorm y' : ZMod 4) →
      ∃ p₁ : ℕ, p₁ ≤ m + 1 ∧
        tailWeightDiff y y' ⟨0, Nat.succ_pos m⟩ = 0 ∧
        (∀ i : Fin (m + 1), |tailWeightDiff y y' i| ≤ 2) ∧
        ((∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff y y' i) ∨
          (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff y y' i ≤ 0)) ∧
        ((∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff y y' i) ∨
          (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff y y' i ≤ 0))) :
    x = x' := by
  have hn2 : 2 ≤ n := two_le_length_of_mem_songCaiNguyenCode hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hwt := (hammingNorm_modEq_of_mem_songCaiNguyenCode hx).trans
    (hammingNorm_modEq_of_mem_songCaiNguyenCode hx').symm
  obtain ⟨p₁, hp₁, hu0, hub, hb1, hb2⟩ := hw m rfl hwt
  exact eq_of_songCaiNguyenCode_of_two_signBlocks hx hx' (fun _ ↦ hu0) hub p₁ hp₁ hb1 hb2

/-! ### Section IV-A: Case (i) — $e_1 < d_1$ and $e_2 < d_1$ -/

/-- Equation `\eqref{xxp-case1-1}`: piecewise formula for $u_i(x, x')$ in Case (i)
($e_1 < d_1 \le d_2$ and $e_2 < d_1 \le d_2$), with $\lambda_1 = \min\{e_1, e_2\}$ and
$\lambda_2 = \max\{e_1, e_2\}$. -/
theorem case1_tailWeightDiff_eq {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (he1 : e₁ < d₁) (he2 : e₂ < d₁) :
    let lam₁ : Fin (m + 1) := min e₁ e₂
    let lam₂ : Fin (m + 1) := max e₁ e₂
    (∀ i : Fin (m + 1), i ≤ lam₁ → tailWeightDiff x x' i = 0) ∧
    (∀ i : Fin (m + 1), lam₁ < i → i ≤ lam₂ →
      tailWeightDiff x x' i = ((x lam₂).val : ℤ) - ((x' lam₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), lam₂ < i → i ≤ d₁ → tailWeightDiff x x' i = 0) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i → tailWeightDiff x x' i = 0) := by
  intro lam₁ lam₂
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  obtain ⟨_, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
  · have hid1 : i ≤ d₁ := hi.trans (min_le_left _ _ |>.trans he1.le)
    have hie1 : i ≤ e₁ := hi.trans (min_le_left _ _)
    have hie2 : i ≤ e₂ := hi.trans (min_le_right _ _)
    rw [h1 i hid1]
    simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul]
  · have hid1 : i ≤ d₁ := hi2.trans (max_le he1.le he2.le)
    rw [h1 i hid1]
    rcases lt_trichotomy e₁ e₂ with h12 | rfl | h21
    · have hlam1 : lam₁ = e₁ := min_eq_left h12.le
      have hlam2 : lam₂ = e₂ := max_eq_right h12.le
      rw [hlam1] at hi1
      rw [hlam2] at hi2 ⊢
      have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt hi1
      simp only [hnot1, ↓reduceIte, hi2, zero_sub, neg_mul, one_mul]
      have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inl he2)
      rw [flipAt_apply_ne _ h12.ne', flipAt_apply_self] at hflip
      exact (int_sub_eq_neg_two_mul_sub_one hflip rfl).symm
    · dsimp only [lam₁, lam₂] at hi1 hi2
      simp only [min_self, max_self] at hi1 hi2
      exact absurd (hi1.trans_le hi2) (lt_irrefl _)
    · have hlam1 : lam₁ = e₂ := min_eq_right h21.le
      have hlam2 : lam₂ = e₁ := max_eq_left h21.le
      rw [hlam1] at hi1
      rw [hlam2] at hi2 ⊢
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi1
      simp only [hi2, ↓reduceIte, hnot2, sub_zero, one_mul]
      have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inl he1)
      rw [flipAt_apply_self, flipAt_apply_ne _ h21.ne'] at hflip
      exact (int_sub_eq_two_mul_sub_one hflip hxe).symm
  · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((le_max_left e₁ e₂).trans_lt hi1)
    have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((le_max_right e₁ e₂).trans_lt hi1)
    rw [h1 i hi2]
    simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]
  · have hnot1 : ¬ (i < e₁) := not_lt_of_gt (he1.trans hi1)
    have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (he2.trans hi1)
    rw [h2 i hi1 hi2]
    simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul, add_zero]
  · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((he1.le.trans hd).trans_lt hi)
    have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((he2.le.trans hd).trans_lt hi)
    rw [h3 i hi]
    simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]

/-- **Claim 1** (Section IV-A, `arXiv:2201.02013v1`, lines 541–544): in Case (i)
($e_1 < d_1 \le d_2$ and $e_2 < d_1 \le d_2$), setting $p_1 = \max\{e_1, e_2\} + 1$ ($0$-based),
$u_i(x, x')$ has constant sign on $\{i < p_1\}$ and on $\{p_1 \le i\}$, and
$\lvert u_i(x, x') \rvert \le 1$ for all $i$. -/
theorem claim1_case1 {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (he1 : e₁ < d₁) (he2 : e₂ < d₁) :
    let p₁ : ℕ := (max e₁ e₂).val + 1
    p₁ ≤ m + 1 ∧
      ((∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0)) ∧
      ((∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1) := by
  intro p₁
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  have hp1_le : p₁ ≤ m + 1 := (max e₁ e₂).isLt
  have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
    rcases le_total e₁ e₂ with h12 | h21
    · have hmax : (max e₁ e₂).val = e₂.val := congrArg Fin.val (max_eq_right h12)
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · left
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        rw [h1 i (hie2.trans he2.le), hs]
        split_ifs <;> omega
      · right
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        rw [h1 i (hie2.trans he2.le), hs]
        split_ifs <;> omega
    · have hmax : (max e₁ e₂).val = e₁.val := congrArg Fin.val (max_eq_left h21)
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · right
        intro i hi
        have hie1 : i ≤ e₁ := Fin.le_def.mpr (by omega)
        rw [h1 i (hie1.trans he1.le), hs]
        split_ifs <;> omega
      · left
        intro i hi
        have hie1 : i ≤ e₁ := Fin.le_def.mpr (by omega)
        rw [h1 i (hie1.trans he1.le), hs]
        split_ifs <;> omega
  have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
    rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
    · left
      intro i hi
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      have he1_lt : e₁ < i :=
        Fin.lt_def.mpr (by have := Fin.le_def.mp (le_max_left e₁ e₂); omega)
      have he2_lt : e₂ < i :=
        Fin.lt_def.mpr (by have := Fin.le_def.mp (le_max_right e₁ e₂); omega)
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1]
        simp only [not_le_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
          le_refl]
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
            add_zero, sub_zero]
          exact hxi0
        · rw [h3 i hd2i]
          simp only [not_le_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
            le_refl]
    · right
      intro i hi
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      have he1_lt : e₁ < i :=
        Fin.lt_def.mpr (by have := Fin.le_def.mp (le_max_left e₁ e₂); omega)
      have he2_lt : e₂ < i :=
        Fin.lt_def.mpr (by have := Fin.le_def.mp (le_max_right e₁ e₂); omega)
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1]
        simp only [not_le_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
          le_refl]
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
            add_zero]
          omega
        · rw [h3 i hd2i]
          simp only [not_le_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
            le_refl]
  have habs : ∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1 := by
    intro i
    rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs <;>
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc <;>
      rcases zmod2_val_eq_zero_or_one (x i) with hx | hx
    all_goals
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        split_ifs <;> rw [abs_le] <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · have he1_lt : e₁ < i := he1.trans hd1i
          have he2_lt : e₂ < i := he2.trans hd1i
          rw [h2 i hd1i hid2, hs, hc, hx]
          simp only [not_lt_of_gt he1_lt, not_le_of_gt he2_lt, ↓reduceIte, sub_self, zero_mul,
            add_zero, abs_le]
          omega
        · rw [h3 i hd2i, hs]
          split_ifs <;> rw [abs_le] <;> omega
  exact ⟨hp1_le, hb1, hb2, habs⟩

/-- **Case (i)** (Section IV-A, `arXiv:2201.02013v1`, lines 439–573): if $x, x' \in
\mathscr{C}_n(c_0, c_1, c_2)$ satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with $d_1 \le d_2$,
$e_1 < d_1$, and $e_2 < d_1$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_case1 {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (he1 : e₁ < d₁) (he2 : e₂ < d₁) :
    x = x' := by
  refine eq_of_songCaiNguyenCode_of_case_witness hx hx' fun m hm hwt ↦ ?_
  subst hm
  obtain ⟨hu0, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨hp₁, hb1, hb2, _⟩ := claim1_case1 hne₁ hne₂ hd hE hwt he1 he2
  exact ⟨_, hp₁, hu0, hub, hb1, hb2⟩

/-! ### Section IV-B: Case (ii) — $e_1 < d_1 \le e_2 < d_2$ or $e_2 < d_1 < e_1 \le d_2$ -/

/-- Equation `\eqref{xxp-case2-1}`: piecewise formula for $u_i(x, x')$ in Case (ii), separating
subcases $e_1 < d_1 \le e_2 < d_2$ ($\lambda_1 = e_1, \lambda_2 = e_2 + 1$) and
$e_2 < d_1 < e_1 \le d_2$ ($\lambda_1 = e_2, \lambda_2 = e_1$). -/
theorem case2_tailWeightDiff_eq {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4)) :
    (e₁ < d₁ → d₁ ≤ e₂ → ∀ (h3 : e₂ < d₂),
      let lam₂ : Fin (m + 1) :=
        ⟨e₂.val + 1, lt_of_le_of_lt (Fin.lt_def.mp h3) d₂.isLt⟩
      (∀ i : Fin (m + 1), i ≤ e₁ → tailWeightDiff x x' i = 0) ∧
      (∀ i : Fin (m + 1), e₁ < i → i ≤ d₁ →
        tailWeightDiff x x' i = ((x lam₂).val : ℤ) - ((x' e₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₁ < i → i ≤ e₂ →
        tailWeightDiff x x' i =
          ((x i).val : ℤ) + ((x lam₂).val : ℤ) - ((x' e₂).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₂ < i → i ≤ d₂ →
        tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₂ < i → tailWeightDiff x x' i = 0)) ∧
    (e₂ < d₁ → d₁ < e₁ → e₁ ≤ d₂ →
      let lam₂_prev : Fin (m + 1) :=
        ⟨e₁.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) e₁.isLt⟩
      (∀ i : Fin (m + 1), i ≤ e₂ → tailWeightDiff x x' i = 0) ∧
      (∀ i : Fin (m + 1), e₂ < i → i ≤ d₁ →
        tailWeightDiff x x' i = ((x e₁).val : ℤ) - ((x' lam₂_prev).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₁ < i → i < e₁ →
        tailWeightDiff x x' i =
          ((x i).val : ℤ) + ((x e₁).val : ℤ) - ((x' lam₂_prev).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₁ ≤ i → i ≤ d₂ →
        tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₂ < i → tailWeightDiff x x' i = 0)) := by
  obtain ⟨u1, u2, u3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  obtain ⟨_, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  constructor
  · intro he1 hd1e2 he2d2 lam₂
    let j : Fin m := ⟨e₂.val, lt_of_lt_of_le (Fin.lt_def.mp he2d2) (Nat.lt_succ_iff.mp d₂.isLt)⟩
    have hj1 : d₁ ≤ j.castSucc := hd1e2
    have hj2 : j.castSucc < d₂ := he2d2
    have hflip := flipAt_eq_of_delSub_eq_mid hE j hj1 hj2
    have hjsucc : j.succ = lam₂ := Fin.ext rfl
    have hjcast : j.castSucc = e₂ := Fin.ext rfl
    have hjne : lam₂ ≠ e₁ := by
      have hlt : e₁.val < lam₂.val := by
        have := Fin.lt_def.mp (he1.trans_le hd1e2)
        dsimp only [lam₂]
        omega
      exact (Fin.lt_def.mpr hlt).ne'
    have hflip' : flipAt x e₁ lam₂ = flipAt x' e₂ e₂ := by
      simpa only [hjsucc, hjcast] using hflip
    rw [flipAt_apply_ne _ hjne, flipAt_apply_self] at hflip'
    have hbit := int_sub_eq_neg_two_mul_sub_one hflip' rfl
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hid1 : i ≤ d₁ := hi.trans he1.le
      have hie2 : i ≤ e₂ := hid1.trans hd1e2
      rw [u1 i hid1]
      simp only [hi, hie2, ↓reduceIte, sub_self, zero_mul]
    · have hie2 : i ≤ e₂ := hi2.trans hd1e2
      rw [u1 i hi2]
      simp only [not_le_of_gt hi1, hie2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      exact hbit.symm
    · have hid2 : i ≤ d₂ := hi2.trans he2d2.le
      have hnot1 : ¬ (i < e₁) := not_lt_of_gt (he1.trans hi1)
      rw [u2 i hi1 hid2]
      simp only [hnot1, hi2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      linarith
    · have hnot1 : ¬ (i < e₁) := not_lt_of_gt ((he1.le.trans hd1e2).trans_lt hi1)
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi1
      rw [u2 i (hd1e2.trans_lt hi1) hi2]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul, add_zero]
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((he1.le.trans hd).trans_lt hi)
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (he2d2.le.trans_lt hi)
      rw [u3 i hi]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]
  · intro he2 hd1e1 he1d2 lam₂_prev
    have he1_pos : 0 < e₁.val := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hd1e1)
    have he1_lt : e₁.val - 1 < m := by omega
    let j : Fin m := ⟨e₁.val - 1, he1_lt⟩
    have hj1 : d₁ ≤ j.castSucc :=
      Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [j]; have := Fin.lt_def.mp hd1e1; omega)
    have hj2 : j.castSucc < d₂ :=
      Fin.lt_def.mpr (by
        rw [Fin.val_castSucc]; dsimp only [j]; have := Fin.le_def.mp he1d2; omega)
    have hflip := flipAt_eq_of_delSub_eq_mid hE j hj1 hj2
    have hjsucc : j.succ = e₁ := Fin.ext (by rw [Fin.val_succ]; dsimp only [j]; omega)
    have hjcast : j.castSucc = lam₂_prev := Fin.ext rfl
    have hjne : lam₂_prev ≠ e₂ := by
      have hlt : e₂.val < lam₂_prev.val := by
        have := Fin.lt_def.mp he2
        have := Fin.lt_def.mp hd1e1
        dsimp only [lam₂_prev]
        omega
      exact (Fin.lt_def.mpr hlt).ne'
    have hflip' : flipAt x e₁ e₁ = flipAt x' e₂ lam₂_prev := by
      simpa only [hjsucc, hjcast] using hflip
    rw [flipAt_apply_self, flipAt_apply_ne _ hjne] at hflip'
    have hbit := int_sub_eq_two_mul_sub_one hflip' hxe
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hid1 : i ≤ d₁ := hi.trans he2.le
      have hie1 : i ≤ e₁ := hid1.trans hd1e1.le
      rw [u1 i hid1]
      simp only [hie1, hi, ↓reduceIte, sub_self, zero_mul]
    · have hie1 : i ≤ e₁ := hi2.trans hd1e1.le
      rw [u1 i hi2]
      simp only [hie1, not_le_of_gt hi1, ↓reduceIte, sub_zero, one_mul]
      exact hbit.symm
    · have hid2 : i ≤ d₂ := hi2.le.trans he1d2
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (he2.trans hi1)
      rw [u2 i hi1 hid2]
      simp only [hi2, hnot2, ↓reduceIte, sub_zero, one_mul]
      linarith
    · have hnot1 : ¬ (i < e₁) := not_lt_of_ge hi1
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((he2.trans hd1e1).trans_le hi1)
      rw [u2 i (hd1e1.trans_le hi1) hi2]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul, add_zero]
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt (he1d2.trans_lt hi)
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((he2.le.trans hd).trans_lt hi)
      rw [u3 i hi]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]

/-- **Claim 2** (Section IV-B, `arXiv:2201.02013v1`, lines 667–670): in Case (ii), setting
$p_1 = e_2 + 1$ when $e_1 < d_1 \le e_2 < d_2$ and $p_1 = e_1$ when $e_2 < d_1 < e_1 \le d_2$
($0$-based), $u_i(x, x')$ has constant sign on $\{i < p_1\}$ and on $\{p_1 \le i\}$, and
$\lvert u_i(x, x') \rvert \le 2$ for all $i$. -/
theorem claim2_case2 {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (hcase : (e₁ < d₁ ∧ d₁ ≤ e₂ ∧ e₂ < d₂) ∨ (e₂ < d₁ ∧ d₁ < e₁ ∧ e₁ ≤ d₂)) :
    let p₁ : ℕ := if e₁ < d₁ then e₂.val + 1 else e₁.val
    p₁ ≤ m + 1 ∧
      ((∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0)) ∧
      ((∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 2) := by
  intro p₁
  obtain ⟨_, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  have hp1_le : p₁ ≤ m + 1 := by
    dsimp only [p₁]
    split_ifs
    · exact e₂.isLt
    · exact e₁.isLt.le
  rcases hcase with ⟨he1, hd1e2, he2d2⟩ | ⟨he2, hd1e1, he1d2⟩
  · have hp1_eq : p₁ = e₂.val + 1 := by simp [p₁, he1]
    have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · left
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        have hc1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1, hs]
          split_ifs <;> omega
        · rw [h2 i hd1i (hie2.trans he2d2.le), hs]
          simp only [hie2, ↓reduceIte]
          split_ifs <;> omega
      · right
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        have hc0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1, hs]
          split_ifs <;> omega
        · rw [h2 i hd1i (hie2.trans he2d2.le), hs]
          simp only [hie2, ↓reduceIte]
          split_ifs <;> omega
    have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
      · left
        intro i hi
        have he2i : e₂ < i := Fin.lt_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e2.trans_lt he2i
        have he1i : e₁ < i := he1.trans hd1i
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_gt he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            add_zero, sub_zero]
          exact hxi0
        · rw [h3 i hd2i]
          simp only [not_le_of_gt he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            le_refl]
      · right
        intro i hi
        have he2i : e₂ < i := Fin.lt_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e2.trans_lt he2i
        have he1i : e₁ < i := he1.trans hd1i
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_gt he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            add_zero]
          omega
        · rw [h3 i hd2i]
          simp only [not_le_of_gt he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            le_refl]
    exact ⟨hp1_le, hb1, hb2, hub⟩
  · have hnot : ¬ (e₁ < d₁) := not_lt_of_gt hd1e1
    have hp1_eq : p₁ = e₁.val := by simp [p₁, hnot]
    have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · right
        intro i hi
        have hie1_lt : i < e₁ := Fin.lt_def.mpr (by omega)
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        have hc0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1, hs]
          split_ifs <;> omega
        · rw [h2 i hd1i (hie1_lt.le.trans he1d2), hs]
          simp only [hie1_lt, ↓reduceIte]
          split_ifs <;> omega
      · left
        intro i hi
        have hie1_lt : i < e₁ := Fin.lt_def.mpr (by omega)
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        have hc1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1, hs]
          split_ifs <;> omega
        · rw [h2 i hd1i (hie1_lt.le.trans he1d2), hs]
          simp only [hie1_lt, ↓reduceIte]
          split_ifs <;> omega
    have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
      · left
        intro i hi
        have he1i : e₁ ≤ i := Fin.le_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e1.trans_le he1i
        have he2i : e₂ < i := he2.trans hd1i
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_ge he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            add_zero, sub_zero]
          exact hxi0
        · rw [h3 i hd2i]
          simp only [not_le_of_gt (he1d2.trans_lt hd2i), not_le_of_gt he2i, ↓reduceIte, sub_self,
            zero_mul, le_refl]
      · right
        intro i hi
        have he1i : e₁ ≤ i := Fin.le_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e1.trans_le he1i
        have he2i : e₂ < i := he2.trans hd1i
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hc]
          simp only [not_lt_of_ge he1i, not_le_of_gt he2i, ↓reduceIte, sub_self, zero_mul,
            add_zero]
          omega
        · rw [h3 i hd2i]
          simp only [not_le_of_gt (he1d2.trans_lt hd2i), not_le_of_gt he2i, ↓reduceIte, sub_self,
            zero_mul, le_refl]
    exact ⟨hp1_le, hb1, hb2, hub⟩

/-- **Case (ii)** (Section IV-B, `arXiv:2201.02013v1`, lines 620–725): if $x, x' \in
\mathscr{C}_n(c_0, c_1, c_2)$ satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with
$e_1 < d_1 \le e_2 < d_2$ or $e_2 < d_1 < e_1 \le d_2$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_case2 {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hcase : (e₁ < d₁ ∧ d₁ ≤ e₂ ∧ e₂ < d₂) ∨ (e₂ < d₁ ∧ d₁ < e₁ ∧ e₁ ≤ d₂)) :
    x = x' := by
  refine eq_of_songCaiNguyenCode_of_case_witness hx hx' fun m hm hwt ↦ ?_
  subst hm
  obtain ⟨hu0, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨hp₁, hb1, hb2, _⟩ := claim2_case2 hne₁ hne₂ hd hE hwt hcase
  exact ⟨_, hp₁, hu0, hub, hb1, hb2⟩

/-! ### Section IV-C: Case (iii) — $e_1 < d_1 \le d_2 < e_2$ or $e_2 < d_1 \le d_2 < e_1$ -/

/-- Equation `\eqref{xxp-case3-1}`: piecewise formula for $u_i(x, x')$ in Case (iii)
($e_1 < d_1 \le d_2 < e_2$ or $e_2 < d_1 \le d_2 < e_1$), with $\lambda_1 = \min\{e_1, e_2\}$
and $\lambda_2 = \max\{e_1, e_2\}$. -/
theorem case3_tailWeightDiff_eq {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (hcase : (e₁ < d₁ ∧ d₂ < e₂) ∨ (e₂ < d₁ ∧ d₂ < e₁)) :
    let lam₁ : Fin (m + 1) := min e₁ e₂
    let lam₂ : Fin (m + 1) := max e₁ e₂
    (∀ i : Fin (m + 1), i ≤ lam₁ → tailWeightDiff x x' i = 0) ∧
    (∀ i : Fin (m + 1), lam₁ < i → i ≤ d₁ →
      tailWeightDiff x x' i = ((x lam₂).val : ℤ) - ((x' lam₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      tailWeightDiff x x' i =
        ((x i).val : ℤ) + ((x lam₂).val : ℤ) - ((x' d₂).val : ℤ) - ((x' lam₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i → i ≤ lam₂ →
      tailWeightDiff x x' i = ((x lam₂).val : ℤ) - ((x' lam₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), lam₂ < i → tailWeightDiff x x' i = 0) := by
  intro lam₁ lam₂
  obtain ⟨u1, u2, u3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  obtain ⟨_, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  rcases hcase with ⟨he1, he2⟩ | ⟨he2, he1⟩
  · have h12 : e₁ < e₂ := (he1.trans_le hd).trans he2
    have hlam1 : lam₁ = e₁ := min_eq_left h12.le
    have hlam2 : lam₂ = e₂ := max_eq_right h12.le
    have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr he2)
    rw [flipAt_apply_ne _ h12.ne', flipAt_apply_self] at hflip
    have hbit := int_sub_eq_neg_two_mul_sub_one hflip rfl
    rw [hlam1, hlam2]
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hid1 : i ≤ d₁ := hi.trans he1.le
      have hie2 : i ≤ e₂ := hi.trans h12.le
      rw [u1 i hid1]
      simp only [hi, hie2, ↓reduceIte, sub_self, zero_mul]
    · have hie2 : i ≤ e₂ := hi2.trans (hd.trans he2.le)
      rw [u1 i hi2]
      simp only [not_le_of_gt hi1, hie2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      exact hbit.symm
    · have hnot1 : ¬ (i < e₁) := not_lt_of_gt (he1.trans hi1)
      have hie2 : i ≤ e₂ := hi2.trans he2.le
      rw [u2 i hi1 hi2]
      simp only [hnot1, hie2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      linarith
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((he1.le.trans hd).trans_lt hi1)
      rw [u3 i hi1]
      simp only [hnot1, hi2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      exact hbit.symm
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt (h12.trans hi)
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi
      rw [u3 i (he2.trans hi)]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]
  · have h21 : e₂ < e₁ := (he2.trans_le hd).trans he1
    have hlam1 : lam₁ = e₂ := min_eq_right h21.le
    have hlam2 : lam₂ = e₁ := max_eq_left h21.le
    have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr he1)
    rw [flipAt_apply_self, flipAt_apply_ne _ h21.ne'] at hflip
    have hbit := int_sub_eq_two_mul_sub_one hflip hxe
    rw [hlam1, hlam2]
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hid1 : i ≤ d₁ := hi.trans he2.le
      have hie1 : i ≤ e₁ := hi.trans h21.le
      rw [u1 i hid1]
      simp only [hie1, hi, ↓reduceIte, sub_self, zero_mul]
    · have hie1 : i ≤ e₁ := hi2.trans (hd.trans he1.le)
      rw [u1 i hi2]
      simp only [hie1, not_le_of_gt hi1, ↓reduceIte, sub_zero, one_mul]
      exact hbit.symm
    · have hie1 : i < e₁ := hi2.trans_lt he1
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (he2.trans hi1)
      rw [u2 i hi1 hi2]
      simp only [hie1, hnot2, ↓reduceIte, sub_zero, one_mul]
      linarith
    · have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((he2.le.trans hd).trans_lt hi1)
      rw [u3 i hi1]
      simp only [hi2, hnot2, ↓reduceIte, sub_zero, one_mul]
      exact hbit.symm
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt hi
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (h21.trans hi)
      rw [u3 i (he1.trans hi)]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]

/-- **Claim 3** (Section IV-C, `arXiv:2201.02013v1`, lines 819–820): in Case (iii)
($e_1 < d_1 \le d_2 < e_2$ or $e_2 < d_1 \le d_2 < e_1$), $u_i(x, x')$ has constant sign
across all coordinates $i$, and $\lvert u_i(x, x') \rvert \le 2$ for all $i$. -/
theorem claim3_case3 {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (hcase : (e₁ < d₁ ∧ d₂ < e₂) ∨ (e₂ < d₁ ∧ d₂ < e₁)) :
    ((∀ i : Fin (m + 1), 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin (m + 1), tailWeightDiff x x' i ≤ 0)) ∧
    (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 2) := by
  obtain ⟨_, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  have hc0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
  have hc1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
  rcases hcase with ⟨he1, he2⟩ | ⟨he2, he1⟩
  · refine ⟨?_, hub⟩
    rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
    · left
      intro i
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        simp only [hid1.trans (hd.trans he2.le), ↓reduceIte]
        split_ifs <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [not_lt_of_gt (he1.trans hd1i), hid2.trans he2.le, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt ((he1.le.trans hd).trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega
    · right
      intro i
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        simp only [hid1.trans (hd.trans he2.le), ↓reduceIte]
        split_ifs <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [not_lt_of_gt (he1.trans hd1i), hid2.trans he2.le, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt ((he1.le.trans hd).trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega
  · refine ⟨?_, hub⟩
    rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
    · right
      intro i
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        simp only [hid1.trans (hd.trans he1.le), ↓reduceIte]
        split_ifs <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [hid2.trans_lt he1, not_le_of_gt (he2.trans hd1i), ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt ((he2.le.trans hd).trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega
    · left
      intro i
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        simp only [hid1.trans (hd.trans he1.le), ↓reduceIte]
        split_ifs <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [hid2.trans_lt he1, not_le_of_gt (he2.trans hd1i), ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt ((he2.le.trans hd).trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega

/-- **Case (iii)** (Section IV-C, `arXiv:2201.02013v1`, lines 774–874): if $x, x' \in
\mathscr{C}_n(c_0, c_1, c_2)$ satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with
$e_1 < d_1 \le d_2 < e_2$ or $e_2 < d_1 \le d_2 < e_1$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_case3 {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hcase : (e₁ < d₁ ∧ d₂ < e₂) ∨ (e₂ < d₁ ∧ d₂ < e₁)) :
    x = x' := by
  refine eq_of_songCaiNguyenCode_of_case_witness hx hx' fun m hm hwt ↦ ?_
  subst hm
  obtain ⟨hu0, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨hsign, _⟩ := claim3_case3 hne₁ hne₂ hd hE hwt hcase
  exact ⟨m + 1, le_rfl, hu0, hub,
    (by rcases hsign with h | h <;> [left; right] <;> exact fun i _ ↦ h i),
    Or.inl fun i hi ↦ absurd hi (not_le_of_gt i.isLt)⟩

end Papers.arxiv_2201_02013
