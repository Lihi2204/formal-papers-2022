module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongsheng Wu, Xiande Zhang, "Balanced
   reconstruction codes for single edits", arXiv:2207.00832 (v1),
   https://arxiv.org/abs/2207.00832. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00832.Defs
public import Papers.arxiv_2207_00832.BallIntersections
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# Period-Constrained Balanced Words and Inversion Number Differences

Formalizes Section 3.2 (`main.tex:535-650`) and the inversion-number confusability bounds used in
Sections 3.2 and 4 (`main.tex:665, 715, 729, 764`) of Wu and Zhang (`arXiv:2207.00832v1`) under
standard Lean axioms.

## Main declarations

- `periodicFreeBalancedWords_six_one_two_card`, `example_inversionCount`: examples
  $\mathcal{R}_2^b(6, 1, 2)$ and $\mathrm{Inv}(1010110) = 7$.
- `periodicFreeBalancedWords_mono_m`, `periodicFreeBalancedWords_anti_l`: monotonicity of
  $\mathcal{R}_2^b(n, \ell, m)$.
- `card_periodicFreeBalancedWords_one_ge`, `card_periodicFreeBalancedWords_one_clog_ge`:
  lower bounds for $\mathcal{R}_2^b(n, 1, m)$.
- `card_periodicFreeBalancedWords_two_ge`, `card_periodicFreeBalancedWords_two_clog_ge`:
  lower bounds for $\mathcal{R}_2^b(n, 2, m)$.
- `listInversions`, `inversionCount_swap_diff_of_eq_outside`,
  `abs_sub_inversionCount_of_typeAConfusable`, `abs_sub_inversionCount_of_typeBConfusable`:
  direct proof of inversion-number separation (`\cite[Theorem 17]{CKNY21}`).
- `not_typeAConfusable_of_inversionCount_mod_eq`,
  `not_typeA_one_not_typeB_of_inversionCount_mod_eq`,
  `not_typeA_not_typeB_of_inversionCount_mod_eq`: non-confusability modulo $1 + P / 2$ or $1 + P$.

## Source correspondence & errata

`main.tex:543-545, 549-612, 647-649, 665, 715, 729, 764`. No source discrepancies in this module
(see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2207_00832

open Finset

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    exact (ZMod.val_eq_zero a).mp (by omega)
  · right
    have hcast : a = ((a.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val a).symm
    rw [hcast, h1]
    norm_num

/-! ### 1. Monotonicity and period-1 / period-2 characterizations -/

/-- $\mathcal{R}_2^b(n, \ell, m)$ is monotone increasing in the maximum period-subword length
bound $m$. -/
theorem periodicFreeBalancedWords_mono_m {n l m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    periodicFreeBalancedWords n l m₁ ⊆ periodicFreeBalancedWords n l m₂ := by
  intro c hc
  rw [mem_periodicFreeBalancedWords] at hc ⊢
  exact ⟨hc.1, fun k s hk l' hl' hp ↦ (hc.2 k s hk l' hl' hp).trans hm⟩

/-- $\mathcal{R}_2^b(n, \ell, m)$ is antitone in the period threshold $\ell$. -/
theorem periodicFreeBalancedWords_anti_l {n l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) :
    periodicFreeBalancedWords n l₂ m ⊆ periodicFreeBalancedWords n l₁ m := by
  intro c hc
  rw [mem_periodicFreeBalancedWords] at hc ⊢
  exact ⟨hc.1, fun k s hk l' hl' hp ↦ hc.2 k s hk l' (hl'.trans hl) hp⟩

/-- $\mathcal{R}_2^b(n, \ell, m) \subseteq U_n$. -/
theorem periodicFreeBalancedWords_subset_balancedWords (n l m : ℕ) :
    periodicFreeBalancedWords n l m ⊆ balancedWords n := fun _ hc ↦
  (mem_periodicFreeBalancedWords.mp hc).1

private theorem periodicFreeBalancedWords_eq_balancedWords_of_le {n l m : ℕ} (hnm : n ≤ m) :
    periodicFreeBalancedWords n l m = balancedWords n :=
  Finset.Subset.antisymm (periodicFreeBalancedWords_subset_balancedWords n l m)
    fun _ hc ↦ mem_periodicFreeBalancedWords.mpr ⟨hc, fun k s hk l' _ hp ↦ by
      rw [hasPeriod_iff] at hp; omega⟩

private theorem hasPeriod_one_iff {k : ℕ} (u : Fin k → ZMod 2) :
    HasPeriod u 1 ↔ 2 ≤ k ∧ ∀ i : Fin k, u i = u ⟨0, i.pos⟩ := by
  rw [hasPeriod_iff]
  refine ⟨fun ⟨_, hk, hstep, _⟩ ↦ ⟨by omega, fun ⟨idx, hi⟩ ↦ ?_⟩, fun ⟨hk, h⟩ ↦
    ⟨le_rfl, by omega, fun i hi ↦ (h ⟨i, by omega⟩).trans (h ⟨i + 1, hi⟩).symm,
      fun _ _ _ ↦ by omega⟩⟩
  induction idx with
  | zero => rfl
  | succ j ih => exact (hstep j hi).symm.trans (ih (Nat.lt_of_succ_lt hi))

private theorem hasPeriod_two_iff {k : ℕ} (u : Fin k → ZMod 2) :
    HasPeriod u 2 ↔ ∃ hk : 3 ≤ k, u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ ∧
      ∀ i : Fin k, u i = if i.val % 2 = 0 then u ⟨0, by omega⟩ else u ⟨1, by omega⟩ := by
  rw [hasPeriod_iff]
  refine ⟨fun ⟨_, hk, hstep, hmin⟩ ↦ ?_, fun ⟨hk, h01, hpat⟩ ↦ ⟨by omega, by omega,
    fun i hi ↦ by
      rw [hpat ⟨i, by omega⟩, hpat ⟨i + 2, hi⟩]; simp [show (i + 2) % 2 = i % 2 by omega],
    fun l' hl1 hl2 h1 ↦ by obtain rfl : l' = 1 := (by omega); exact h01 (h1 0 (by omega))⟩⟩
  have h01 : u ⟨0, by omega⟩ ≠ u ⟨1, by omega⟩ := fun heq ↦ hmin 1 le_rfl (by omega) (by
    have hconst : ∀ i : ℕ, (hi : i < k) → u ⟨i, hi⟩ = u ⟨0, by omega⟩ := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ j ih =>
        intro hj; rcases j with _ | _ | j
        · rfl
        · exact heq.symm
        · exact (hstep j hj).symm.trans (ih j (by omega) (by omega))
    exact fun i hi ↦ (hconst i (by omega)).trans (hconst (i + 1) hi).symm)
  refine ⟨by omega, h01, fun ⟨idx, hi⟩ ↦ ?_⟩
  induction idx using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | _ | j
    · rfl
    · rfl
    · simpa [show (j + 2) % 2 = j % 2 by omega] using
        (hstep j hi).symm.trans (ih j (by omega) (by omega))

/-- For $m \ge 1$, a balanced word belongs to $\mathcal{R}_2^b(n, 1, m)$ iff it contains no
constant contiguous subword of length $m + 1$. -/
theorem mem_periodicFreeBalancedWords_one_iff {n m : ℕ} (hm : 1 ≤ m) {c : Fin n → ZMod 2} :
    c ∈ periodicFreeBalancedWords n 1 m ↔
      c ∈ balancedWords n ∧
        ¬ ∃ (s : ℕ) (hs : s + (m + 1) ≤ n),
          ∀ t : Fin (m + 1), c ⟨s + t.val, by omega⟩ = c ⟨s, by omega⟩ := by
  rw [mem_periodicFreeBalancedWords]
  refine ⟨fun ⟨hc, hfree⟩ ↦ ⟨hc, fun ⟨s, hs, hconst⟩ ↦ ?_⟩, fun ⟨hc, hno⟩ ↦
    ⟨hc, fun k s hk l' hl' hp ↦ ?_⟩⟩
  · have := hfree (m + 1) s hs 1 le_rfl ((hasPeriod_one_iff _).mpr ⟨by omega, hconst⟩); omega
  · obtain rfl : l' = 1 := by rw [hasPeriod_iff] at hp; omega
    rw [hasPeriod_one_iff] at hp; by_contra hkm
    exact hno ⟨s, by omega, fun t ↦ (hp.2 ⟨t.val, by omega⟩).trans (hp.2 ⟨0, by omega⟩).symm⟩

/-! ### 2. Concrete examples (`main.tex:543-545, 649`) -/

private def hasNoRunThreeBool (c : Fin 6 → ZMod 2) : Bool :=
  (Finset.univ.filter fun s : Fin 4 ↦
    c ⟨s.val, by omega⟩ = c ⟨s.val + 1, by omega⟩ ∧
    c ⟨s.val, by omega⟩ = c ⟨s.val + 2, by omega⟩).card = 0

private theorem mem_periodicFree_six_iff (c : Fin 6 → ZMod 2) :
    c ∈ periodicFreeBalancedWords 6 1 2 ↔
      hammingNorm c = 3 ∧ hasNoRunThreeBool c = true := by
  rw [mem_periodicFreeBalancedWords_one_iff (by decide), mem_balancedWords]
  simp only [Nat.reduceDiv, hasNoRunThreeBool, decide_eq_true_eq, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
  refine ⟨fun ⟨hc, hno⟩ ↦ ⟨hc, fun s h1 h2 ↦ hno ⟨s.val, by omega, fun t ↦ ?_⟩⟩,
    fun ⟨hc, hno⟩ ↦ ⟨hc, fun ⟨s, _, hcst⟩ ↦ hno ⟨s, by omega⟩ (hcst 1).symm (hcst 2).symm⟩⟩
  fin_cases t <;> first | rfl | exact h1.symm | exact h2.symm

/-- Explicit list of the 14 words in $\mathcal{R}_2^b(6, 1, 2)$ (`main.tex:543-545`). -/
def periodicFreeSixWords : Finset (Fin 6 → ZMod 2) :=
  { ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0],
    ![1, 0, 1, 0, 0, 1], ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 0, 1], ![0, 1, 1, 0, 1, 0],
    ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 0, 1, 1],
    ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 1, 1] }

theorem periodicFreeSixWords_def : periodicFreeSixWords =
    { ![1, 1, 0, 1, 0, 0], ![1, 1, 0, 0, 1, 0], ![1, 0, 1, 1, 0, 0], ![1, 0, 1, 0, 1, 0],
      ![1, 0, 1, 0, 0, 1], ![1, 0, 0, 1, 1, 0], ![1, 0, 0, 1, 0, 1], ![0, 1, 1, 0, 1, 0],
      ![0, 1, 1, 0, 0, 1], ![0, 1, 0, 1, 1, 0], ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 0, 1, 1],
      ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 1, 1] } := by
  unfold periodicFreeSixWords; rfl

/-- $\mathcal{R}_2^b(6, 1, 2)$ equals the explicit 14-element set `periodicFreeSixWords`
(`main.tex:543-545`). -/
theorem periodicFreeBalancedWords_six_one_two_eq :
    periodicFreeBalancedWords 6 1 2 = periodicFreeSixWords := by
  ext c; rw [mem_periodicFree_six_iff]
  exact (by revert c; decide : (hammingNorm c = 3 ∧ hasNoRunThreeBool c = true) ↔
    c ∈ periodicFreeSixWords)

/-- $|\mathcal{R}_2^b(6, 1, 2)| = 14$ (`main.tex:543-545`). -/
theorem periodicFreeBalancedWords_six_one_two_card :
    (periodicFreeBalancedWords 6 1 2).card = 14 := by
  rw [periodicFreeBalancedWords_six_one_two_eq]; decide

/-- Example $\mathrm{Inv}(1010110) = 7$ (`main.tex:649`). -/
theorem example_inversionCount :
    inversionCount (![1, 0, 1, 0, 1, 1, 0] : Fin 7 → ZMod 2) = 7 := by
  rw [inversionCount_def]; decide

/-! ### 3. Binomial bounds and Lemmas  and  -/

private theorem two_mul_choose_step {r t : ℕ} (hr : 0 < r) :
    2 * (2 * r - (t + 1)).choose r ≤ (2 * r - t).choose r := by
  by_cases hrt : r ≤ t
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have hid := Nat.choose_mul_succ_eq (2 * r - (t + 1)) r
    rw [show 2 * r - (t + 1) + 1 = 2 * r - t by omega] at hid
    exact Nat.le_of_mul_le_mul_right (by nlinarith [show 2 * (2 * r - t - r) ≤ 2 * r - t by omega])
      (by omega)

private theorem two_pow_mul_choose_right_le {r m : ℕ} (hm : m ≤ 2 * r) :
    2 ^ m * (2 * r - m).choose r ≤ (2 * r).choose r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · obtain rfl : m = 0 := (by omega)
    simp
  · induction m with
    | zero => simp
    | succ m ih =>
      calc 2 ^ (m + 1) * (2 * r - (m + 1)).choose r
          = 2 ^ m * (2 * (2 * r - (m + 1)).choose r) := by ring
        _ ≤ 2 ^ m * (2 * r - m).choose r := Nat.mul_le_mul_left _ (two_mul_choose_step hr)
        _ ≤ (2 * r).choose r := ih (by omega)

/-- Binomial shrinkage bound $2^p \binom{n - m}{n/2 - p} \le \binom{n}{n/2}$ for even $n$ and
$p \le m \le n$ with $2p \le n$. -/
theorem two_pow_mul_choose_le_choose {n m p : ℕ} (heven : Even n)
    (hpm : p ≤ m) (hmn : m ≤ n) (hp : 2 * p ≤ n) :
    2 ^ p * (n - m).choose (n / 2 - p) ≤ n.choose (n / 2) := by
  obtain ⟨r, rfl⟩ := heven
  rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega]
  have hsymm : (2 * r - p).choose (r - p) = (2 * r - p).choose r := by
    rw [← Nat.choose_symm (by omega), show 2 * r - p - (r - p) = r by omega]
  calc 2 ^ p * (2 * r - m).choose (r - p)
      ≤ 2 ^ p * (2 * r - p).choose (r - p) :=
        Nat.mul_le_mul_left _ (Nat.choose_le_choose (r - p) (by omega))
    _ = 2 ^ p * (2 * r - p).choose r := by rw [hsymm]
    _ ≤ (2 * r).choose r := two_pow_mul_choose_right_le (by omega)

private theorem two_mul_sub_mul_choose_le {n m k : ℕ} (hm : m < n) (hle : n ≤ 2 * m + 2 * k) :
    2 * (n - m) * (n - m - 1).choose k ≤ n * (n - m).choose k := by
  by_cases hkn : n - m ≤ k
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have hid := Nat.choose_mul_succ_eq (n - m - 1) k
    rw [show n - m - 1 + 1 = n - m by omega] at hid
    nlinarith [show 2 * (n - m - k) ≤ n by omega]

private def sliceSplitEquiv (s L n : ℕ) (hsm : s + L ≤ n) : Fin (n - L) ⊕ Fin L ≃ Fin n where
  toFun
    | Sum.inl i => if hi : i.val < s then ⟨i.val, by omega⟩ else ⟨i.val + L, by omega⟩
    | Sum.inr t => ⟨s + t.val, by omega⟩
  invFun j :=
    if h1 : j.val < s then Sum.inl ⟨j.val, by omega⟩
    else if h2 : j.val < s + L then Sum.inr ⟨j.val - s, by omega⟩
    else Sum.inl ⟨j.val - L, by omega⟩
  left_inv x := by
    rcases x with i | t <;> dsimp
    · by_cases hi : i.val < s
      · simp [hi]
      · simp only [hi, ↓reduceDIte]; split_ifs <;> try (exfalso; omega)
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · split_ifs <;> try (exfalso; omega)
      exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv j := by
    dsimp; by_cases h1 : j.val < s
    · simp [h1]
    · by_cases h2 : j.val < s + L <;> simp only [h1, ↓reduceDIte, h2]
      · exact Fin.ext (by dsimp; omega)
      · split_ifs <;> [(exfalso; omega); exact Fin.ext (by dsimp; omega)]

private def deleteSlice {n : ℕ} (s L : ℕ) (hsm : s + L ≤ n) (c : Fin n → ZMod 2) :
    Fin (n - L) → ZMod 2 := fun i ↦ c (sliceSplitEquiv s L n hsm (Sum.inl i))

private theorem hammingNorm_eq_deleteSlice_add {n s L : ℕ} (hsm : s + L ≤ n)
    (c : Fin n → ZMod 2) :
    hammingNorm c = hammingNorm (deleteSlice s L hsm c) +
      (Finset.univ.filter fun t : Fin L ↦ c ⟨s + t.val, by omega⟩ ≠ 0).card := by
  simp only [hammingNorm, Finset.card_filter]
  rw [← Fintype.sum_equiv (sliceSplitEquiv s L n hsm)
    (fun x ↦ if c (sliceSplitEquiv s L n hsm x) ≠ 0 then 1 else 0)
    (fun j ↦ if c j ≠ 0 then 1 else 0) (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl

private theorem card_filter_slice_eq_le {n s L : ℕ} (hsm : s + L ≤ n)
    (pat : Fin L → ZMod 2) {k : ℕ}
    (hk : ∀ c ∈ (balancedWords n).filter (fun c ↦ ∀ t : Fin L,
        c ⟨s + t.val, by omega⟩ = pat t),
      hammingNorm (deleteSlice s L hsm c) = k) :
    ((balancedWords n).filter fun c ↦
      ∀ t : Fin L, c ⟨s + t.val, by omega⟩ = pat t).card ≤ (n - L).choose k := by
  let S := (balancedWords n).filter fun c ↦ ∀ t : Fin L, c ⟨s + t.val, by omega⟩ = pat t
  have hinj : Set.InjOn (deleteSlice s L hsm) (S : Set (Fin n → ZMod 2)) := by
    intro c₁ hc₁ c₂ hc₂ heq; rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
    ext j; obtain ⟨x, rfl⟩ := (sliceSplitEquiv s L n hsm).surjective j
    rcases x with i | t
    · exact congrFun heq i
    · exact (hc₁.2 t).trans (hc₂.2 t).symm
  rw [← Finset.card_image_of_injOn hinj, ← card_filter_hammingNorm_eq (n - L) k]
  refine Finset.card_le_card fun c' hc' ↦ ?_
  rcases Finset.mem_image.mp hc' with ⟨c, hcS, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk c hcS⟩

private theorem card_sdiff_le_two_mul_choose {n m k : ℕ} {S T : Finset (Fin n → ZMod 2)}
    (F : Fin (n - m) × ZMod 2 → Finset (Fin n → ZMod 2))
    (hsub : S \ T ⊆ ((Finset.univ : Finset (Fin (n - m))) ×ˢ
      ({0, 1} : Finset (ZMod 2))).biUnion F)
    (hfiber : ∀ (s : Fin (n - m)) (b : ZMod 2), (F (s, b)).card ≤ (n - (m + 1)).choose k) :
    (S \ T).card ≤ 2 * (n - m) * (n - (m + 1)).choose k := by
  let idx := (Finset.univ : Finset (Fin (n - m))) ×ˢ ({0, 1} : Finset (ZMod 2))
  have hidx : idx.card = 2 * (n - m) := by
    simp [idx, Finset.card_product, Finset.card_pair (by decide : (0 : ZMod 2) ≠ 1), mul_comm]
  calc (S \ T).card ≤ (idx.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ idx, (F p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ idx, (n - (m + 1)).choose k := Finset.sum_le_sum fun ⟨s, b⟩ _ ↦ hfiber s b
    _ = 2 * (n - m) * (n - (m + 1)).choose k := by rw [Finset.sum_const, hidx, smul_eq_mul]

private theorem sdiff_real_bound_of_choose {n m p k : ℕ} {A B : Finset (Fin n → ZMod 2)}
    (hsub : B ⊆ A) (hmn : m < n) (hle : n ≤ 2 * m + 2 * k)
    (hsdiff : (A \ B).card ≤ 2 * (n - m) * (n - (m + 1)).choose k)
    (hpow : 2 ^ p * (n - m).choose k ≤ n.choose (n / 2)) :
    (A.card : ℝ) - (B.card : ℝ) ≤ (n.choose (n / 2) : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ p) := by
  have hstep2 : 2 * (n - m) * (n - (m + 1)).choose k ≤ n * (n - m).choose k := by
    rw [show n - (m + 1) = n - m - 1 by omega]; exact two_mul_sub_mul_choose_le hmn hle
  have hnat : 2 ^ p * (A \ B).card ≤ n * n.choose (n / 2) := calc
    2 ^ p * (A \ B).card ≤ 2 ^ p * (n * (n - m).choose k) :=
      Nat.mul_le_mul_left _ (hsdiff.trans hstep2)
    _ = n * (2 ^ p * (n - m).choose k) := by ring
    _ ≤ n * n.choose (n / 2) := Nat.mul_le_mul_left _ hpow
  have hreal : (2 : ℝ) ^ p * ((A.card : ℝ) - (B.card : ℝ)) ≤ (n : ℝ) * (n.choose (n / 2) : ℝ) := by
    have hcast := (Nat.cast_le (α := ℝ)).mpr hnat
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (Finset.card_le_card hsub)] at hcast
    simpa using hcast
  have h1 := (le_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ p)).mpr hreal
  rwa [show ((n : ℝ) * (n.choose (n / 2) : ℝ)) / (2 : ℝ) ^ p =
      (n.choose (n / 2) : ℝ) * ((n : ℝ) * (1 / 2 : ℝ) ^ p) by rw [one_div, inv_pow]; ring] at h1

private theorem clog_half_bound (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ≤
      (n.choose (n / 2) : ℝ) * (1 - (n : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 n + 1)) := by
  have hclog : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 n := by exact_mod_cast Nat.le_pow_clog (by decide) n
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Nat.clog 2 n := by positivity
  have hterm : (n : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 n + 1) ≤ 1 / 2 := by
    rw [show (n : ℝ) * (1 / 2 : ℝ) ^ (Nat.clog 2 n + 1) =
        ((n : ℝ) / (2 : ℝ) ^ Nat.clog 2 n) * (1 / 2 : ℝ) by
      rw [pow_succ, one_div, inv_pow, div_eq_mul_inv]; ring]
    linarith [(div_le_one hpow).mpr hclog]
  nlinarith [show (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) from Nat.cast_nonneg _]

private theorem card_sdiff_periodicFree_one_le {n m : ℕ} (heven : Even n) (hm : 1 ≤ m)
    (hmn : m < n) :
    (balancedWords n \ periodicFreeBalancedWords n 1 m).card ≤
      2 * (n - m) * (n - (m + 1)).choose (n / 2) := by
  let F : Fin (n - m) × ZMod 2 → Finset (Fin n → ZMod 2) := fun p ↦
    (balancedWords n).filter fun c ↦ ∀ t : Fin (m + 1), c ⟨p.1.val + t.val, by omega⟩ = p.2
  refine card_sdiff_le_two_mul_choose F (fun c hc ↦ ?_) (fun s b ↦ ?_)
  · rw [Finset.mem_sdiff, mem_periodicFreeBalancedWords_one_iff hm] at hc
    have hex : ∃ (s : ℕ) (hs : s + (m + 1) ≤ n),
        ∀ t : Fin (m + 1), c ⟨s + t.val, by omega⟩ = c ⟨s, by omega⟩ := by
      by_contra h; exact hc.2 ⟨hc.1, h⟩
    rcases hex with ⟨s, hs, hconst⟩
    refine Finset.mem_biUnion.mpr ⟨(⟨s, by omega⟩, c ⟨s, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.mpr ⟨hc.1, hconst⟩⟩
    rcases zmod2_eq_zero_or_one (c ⟨s, by omega⟩) with hb | hb <;> simp [hb]
  · have hsm : s.val + (m + 1) ≤ n := by omega
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · refine card_filter_slice_eq_le hsm (fun _ ↦ 0) fun c hc ↦ ?_
      rw [Finset.mem_filter, mem_balancedWords] at hc
      have hnorm := hammingNorm_eq_deleteSlice_add hsm c
      have hzero : (Finset.univ.filter fun t : Fin (m + 1) ↦
          c ⟨s.val + t.val, by omega⟩ ≠ 0).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht ↦
          (Finset.mem_filter.mp ht).2 (hc.2 t))
      omega
    · have hone (c) (hc : c ∈ F (s, 1)) : (Finset.univ.filter fun t : Fin (m + 1) ↦
          c ⟨s.val + t.val, by omega⟩ ≠ 0).card = m + 1 := by
        rw [Finset.filter_true_of_mem fun t _ ↦ by simp [(Finset.mem_filter.mp hc).2 t],
          Finset.card_univ, Fintype.card_fin]
      by_cases hmn2 : m + 1 ≤ n / 2
      · obtain ⟨r, rfl⟩ := heven
        rw [← show (r + r - (m + 1)).choose ((r + r) / 2 - (m + 1)) =
            (r + r - (m + 1)).choose ((r + r) / 2) by
          rw [← Nat.choose_symm (by omega), show r + r - (m + 1) - ((r + r) / 2 - (m + 1)) =
            (r + r) / 2 by omega]]
        refine card_filter_slice_eq_le hsm (fun _ ↦ 1) fun c hc ↦ ?_
        have := hammingNorm_eq_deleteSlice_add hsm c; have := hone c hc
        rw [Finset.mem_filter, mem_balancedWords] at hc; omega
      · change (F (s, 1)).card ≤ (n - (m + 1)).choose (n / 2)
        rw [show F (s, 1) = ∅ from Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
          have := hammingNorm_eq_deleteSlice_add hsm c; have := hone c hc
          rw [Finset.mem_filter, mem_balancedWords] at hc; omega]
        simp

/-- Lemma  (`main.tex:549-574`): lower bound on $|\mathcal{R}_2^b(n, 1, m)|$ for
even $n$. -/
theorem card_periodicFreeBalancedWords_one_ge {n m : ℕ} (heven : Even n) :
    (n.choose (n / 2) : ℝ) * (1 - (n : ℝ) * (1 / 2 : ℝ) ^ m) ≤
      ((periodicFreeBalancedWords n 1 m).card : ℝ) := by
  by_cases hmn : n ≤ m
  · rw [periodicFreeBalancedWords_eq_balancedWords_of_le hmn, card_balancedWords]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  · have hmn_lt : m < n := Nat.lt_of_not_le hmn
    by_cases hm0 : m = 0
    · subst hm0
      have hn2 : 2 ≤ n := by obtain ⟨r, rfl⟩ := heven; omega
      have hneg : 1 - (n : ℝ) * (1 / 2 : ℝ) ^ 0 ≤ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; norm_num; linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg).trans (Nat.cast_nonneg _)
    · have hpow : 2 ^ m * (n - m).choose (n / 2) ≤ n.choose (n / 2) := by
        obtain ⟨r, rfl⟩ := heven
        rw [show (r + r) / 2 = r by omega, show r + r = 2 * r by omega]
        exact two_pow_mul_choose_right_le (by omega)
      have hdiv := sdiff_real_bound_of_choose (periodicFreeBalancedWords_subset_balancedWords n 1 m)
        hmn_lt (by obtain ⟨r, rfl⟩ := heven; omega)
        (card_sdiff_periodicFree_one_le heven (Nat.one_le_iff_ne_zero.mpr hm0) hmn_lt) hpow
      rw [card_balancedWords] at hdiv; linarith

/-- Specialization of Lemma  at $m = \lceil \log_2 n \rceil + 1$:
$|\mathcal{R}_2^b(n, 1, \lceil \log_2 n \rceil + 1)| \ge \frac{1}{2}\binom{n}{n/2}$ for even
$n$ (`main.tex:552`). -/
theorem card_periodicFreeBalancedWords_one_clog_ge {n : ℕ} (heven : Even n) :
    (n.choose (n / 2) : ℝ) / 2 ≤
      ((periodicFreeBalancedWords n 1 (Nat.clog 2 n + 1)).card : ℝ) :=
  (clog_half_bound n).trans (card_periodicFreeBalancedWords_one_ge (m := Nat.clog 2 n + 1) heven)

private theorem card_filter_mod2_eq (m r : ℕ) (hr : r < 2) :
    (Finset.univ.filter fun t : Fin (m + 1) ↦ t.val % 2 = r).card = (m + 2 - r) / 2 := by
  have hbij : (Finset.univ.filter fun t : Fin (m + 1) ↦ t.val % 2 = r).card =
      (Finset.univ : Finset (Fin ((m + 2 - r) / 2))).card :=
    Finset.card_bij (fun t ht ↦ ⟨t.val / 2, by simp only [Finset.mem_filter] at ht; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ h1 _ h2 h ↦ by
        rw [Finset.mem_filter] at h1 h2; have := congrArg Fin.val h; dsimp at this; ext; omega)
      (fun k _ ↦ ⟨⟨2 * k.val + r, by have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private theorem card_sdiff_periodicFree_two_le {n m : ℕ} (heven : Even n) (hmn : m < n) :
    (periodicFreeBalancedWords n 1 m \ periodicFreeBalancedWords n 2 m).card ≤
      2 * (n - m) * (n - (m + 1)).choose (n / 2 - (m / 2 + 1)) := by
  let pat : ZMod 2 → Fin (m + 1) → ZMod 2 := fun b t ↦ if t.val % 2 = 0 then b else 1 - b
  let F : Fin (n - m) × ZMod 2 → Finset (Fin n → ZMod 2) := fun p ↦
    (balancedWords n).filter fun c ↦ ∀ t : Fin (m + 1), c ⟨p.1.val + t.val, by omega⟩ = pat p.2 t
  refine card_sdiff_le_two_mul_choose F (fun c hc ↦ ?_) (fun s b ↦ ?_)
  · rw [Finset.mem_sdiff, mem_periodicFreeBalancedWords, mem_periodicFreeBalancedWords] at hc
    rcases hc with ⟨⟨hc_bal, hc1⟩, hnot2⟩
    have hex : ∃ (k s : ℕ) (hk : s + k ≤ n) (l' : ℕ), l' ≤ 2 ∧
        HasPeriod (fun i : Fin k ↦ c ⟨s + i.val, by omega⟩) l' ∧ m < k := by
      by_contra h
      exact hnot2 ⟨hc_bal, fun k s hk l' hl' hp ↦ by
        by_contra; exact h ⟨k, s, hk, l', hl', hp, by omega⟩⟩
    rcases hex with ⟨k, s, hk, l', hl', hp, hmk⟩
    obtain rfl : l' = 2 := by
      by_cases hl1 : l' ≤ 1
      · exact absurd (hc1 k s hk l' hl1 hp) (by omega)
      · omega
    rw [hasPeriod_two_iff] at hp; rcases hp with ⟨hk3, h01, hpat⟩
    have hcomp : c ⟨s + 1, by omega⟩ = 1 - c ⟨s, by omega⟩ := by
      rcases zmod2_eq_zero_or_one (c ⟨s, by omega⟩) with h0 | h1 <;>
        rcases zmod2_eq_zero_or_one (c ⟨s + 1, by omega⟩) with h0' | h1' <;> simp_all
    refine Finset.mem_biUnion.mpr ⟨(⟨s, by omega⟩, c ⟨s, by omega⟩),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_filter.mpr ⟨hc_bal, fun t ↦ ?_⟩⟩
    · rcases zmod2_eq_zero_or_one (c ⟨s, by omega⟩) with hb | hb <;> simp [hb]
    · have hpt := hpat ⟨t.val, by omega⟩; dsimp only at hpt; rw [hpt]
      by_cases hev : t.val % 2 = 0 <;> simp [pat, hev, hcomp]
  · have hsm : s.val + (m + 1) ≤ n := by omega
    rcases zmod2_eq_zero_or_one b with rfl | rfl
    · have hsymm : (n - (m + 1)).choose (n / 2 - (m + 1) / 2) =
          (n - (m + 1)).choose (n / 2 - (m / 2 + 1)) := by
        obtain ⟨r, rfl⟩ := heven
        rw [← Nat.choose_symm (by omega), show r + r - (m + 1) - ((r + r) / 2 - (m + 1) / 2) =
          (r + r) / 2 - (m / 2 + 1) by omega]
      rw [← hsymm]
      refine card_filter_slice_eq_le hsm (pat 0) fun c hc ↦ ?_
      rw [Finset.mem_filter, mem_balancedWords] at hc
      have hnorm := hammingNorm_eq_deleteSlice_add hsm c
      rw [Finset.filter_congr (q := fun t : Fin (m + 1) ↦ t.val % 2 = 1) fun t _ ↦ by
          simp only [hc.2 t, pat]; by_cases h : t.val % 2 = 0 <;> simp [h]; omega,
        card_filter_mod2_eq m 1 (by decide)] at hnorm
      omega
    · refine card_filter_slice_eq_le hsm (pat 1) fun c hc ↦ ?_
      rw [Finset.mem_filter, mem_balancedWords] at hc
      have hnorm := hammingNorm_eq_deleteSlice_add hsm c
      rw [Finset.filter_congr (q := fun t : Fin (m + 1) ↦ t.val % 2 = 0) fun t _ ↦ by
          simp only [hc.2 t, pat]; by_cases h : t.val % 2 = 0 <;> simp [h],
        card_filter_mod2_eq m 0 (by decide)] at hnorm
      omega

/-- The ceiling exponent $\lceil (m - 1) / 2 \rceil$ in Lemma  equals `m / 2`
for all $m \in \mathbb{N}$ (`main.tex:578`). -/
theorem int_ceil_sub_one_div_two_eq (m : ℕ) :
    Int.ceil (((m : ℝ) - 1) / 2) = (m / 2 : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h1 : (((m / 2 : ℤ) - 1 : ℤ) : ℝ) * 2 < (m : ℝ) - 1 := by
    exact_mod_cast (by omega : ((m / 2 : ℤ) - 1) * 2 < (m : ℤ) - 1)
  have h2 : (m : ℝ) - 1 ≤ ((m / 2 : ℤ) : ℝ) * 2 := by
    exact_mod_cast (by omega : (m : ℤ) - 1 ≤ (m / 2 : ℤ) * 2)
  exact ⟨by push_cast at h1 ⊢; linarith, by linarith⟩

/-- Lemma  (`main.tex:576-612`): lower bound on $|\mathcal{R}_2^b(n, 2, m)|$ for
even $n$. -/
theorem card_periodicFreeBalancedWords_two_ge {n m : ℕ} (heven : Even n) :
    (n.choose (n / 2) : ℝ) * (1 - (n : ℝ) * (1 / 2 : ℝ) ^ (m / 2)) ≤
      ((periodicFreeBalancedWords n 2 m).card : ℝ) := by
  by_cases hmn : n ≤ m
  · rw [periodicFreeBalancedWords_eq_balancedWords_of_le hmn, card_balancedWords]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ (by positivity))
  · have hmn_lt : m < n := Nat.lt_of_not_le hmn
    by_cases hm2 : m < 2
    · rw [show m / 2 = 0 by omega]
      have hn2 : 2 ≤ n := by obtain ⟨r, rfl⟩ := heven; omega
      have hneg : 1 - (n : ℝ) * (1 / 2 : ℝ) ^ 0 ≤ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2; norm_num; linarith
      exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg).trans (Nat.cast_nonneg _)
    · have hpow := two_pow_mul_choose_le_choose (p := m / 2 + 1) heven (by omega) hmn_lt.le
        (by obtain ⟨r, rfl⟩ := heven; omega)
      have hdiff := sdiff_real_bound_of_choose
        (periodicFreeBalancedWords_anti_l (n := n) (m := m) (by decide)) hmn_lt
        (by obtain ⟨r, rfl⟩ := heven; omega) (card_sdiff_periodicFree_two_le heven hmn_lt) hpow
      have hcase1 := card_periodicFreeBalancedWords_one_ge (n := n) (m := m) heven
      have hpow_le : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ (m / 2 + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hpow_add : (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ (m / 2 + 1) ≤ (1 / 2 : ℝ) ^ (m / 2) := by
        rw [show (1 / 2 : ℝ) ^ (m / 2) = 2 * (1 / 2 : ℝ) ^ (m / 2 + 1) by rw [pow_succ]; ring]
        linarith
      have hcomb := mul_le_mul_of_nonneg_left hpow_add
        (by positivity : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * (n : ℝ))
      linarith

/-- Specialization of Lemma  at $m = 2\lceil \log_2 n \rceil + 3$:
$|\mathcal{R}_2^b(n, 2, 2\lceil \log_2 n \rceil + 3)| \ge \frac{1}{2}\binom{n}{n/2}$ for even
$n$ (and in particular $n \ge 12$, `main.tex:579`). -/
theorem card_periodicFreeBalancedWords_two_clog_ge {n : ℕ} (heven : Even n) :
    (n.choose (n / 2) : ℝ) / 2 ≤
      ((periodicFreeBalancedWords n 2 (2 * Nat.clog 2 n + 3)).card : ℝ) := by
  have hge := card_periodicFreeBalancedWords_two_ge (m := 2 * Nat.clog 2 n + 3) heven
  rw [show (2 * Nat.clog 2 n + 3) / 2 = Nat.clog 2 n + 1 by omega] at hge
  exact (clog_half_bound n).trans hge

/-! ### 4. Inversion number differences and modular period separation -/

/-- Inversion count on binary lists, counting pairs `(i, j)` with `i < j`, `l[i] = 1`, and
`l[j] = 0`. -/
def listInversions : List (ZMod 2) → ℕ
  | [] => 0
  | a :: t => (if a = 1 then t.count 0 else 0) + listInversions t

@[simp]
theorem listInversions_nil : listInversions [] = 0 := by unfold listInversions; rfl

@[simp]
theorem listInversions_cons (a : ZMod 2) (t : List (ZMod 2)) :
    listInversions (a :: t) = (if a = 1 then t.count 0 else 0) + listInversions t := by
  simp [listInversions]

@[simp]
theorem listInversions_append (u w : List (ZMod 2)) :
    listInversions (u ++ w) = listInversions u + listInversions w + u.count 1 * w.count 0 := by
  induction u with
  | nil => simp
  | cons a t ih =>
    simp only [List.cons_append, listInversions_cons, ih, List.count_append, List.count_cons]
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp [show (0 : ZMod 2) ≠ 1 by decide]
    · simp; ring

private theorem list_count_ofFn {n : ℕ} (x : Fin n → ZMod 2) (b : ZMod 2) :
    (List.ofFn x).count b = ∑ i : Fin n, if x i = b then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    by_cases h : x 0 = b <;> simp [h, add_comm]

/-- `listInversions (List.ofFn x)` agrees with `inversionCount x`. -/
@[simp]
theorem listInversions_ofFn {n : ℕ} (x : Fin n → ZMod 2) :
    listInversions (List.ofFn x) = inversionCount x := by
  induction n with
  | zero => rw [inversionCount_def]; simp
  | succ n ih =>
    rw [List.ofFn_succ, listInversions_cons, ih (fun i ↦ x i.succ),
      list_count_ofFn (fun i ↦ x i.succ) 0]
    simp only [inversionCount_def, Finset.card_filter, Finset.sum_product, Fin.sum_univ_succ,
      Fin.not_lt_zero, false_and, ↓reduceIte, zero_add, Fin.succ_pos, true_and,
      Fin.succ_lt_succ_iff]
    congr 1; split_ifs with h <;> simp [h]

private theorem list_count_zero_add_one (l : List (ZMod 2)) :
    l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons a t ih => rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp <;> omega

/-- Swapping an equal-length, equal-weight middle slice `c` for `c'` changes `inversionCount`
by exactly `listInversions c - listInversions c'`. -/
theorem inversionCount_swap_diff_of_eq_outside {n : ℕ} {x y : Fin n → ZMod 2}
    {u v c c' : List (ZMod 2)} (hx : List.ofFn x = u ++ c ++ v)
    (hy : List.ofFn y = u ++ c' ++ v) (hlen : c.length = c'.length)
    (hcnt : c.count 0 = c'.count 0) :
    (inversionCount x : ℤ) + listInversions c' = (inversionCount y : ℤ) + listInversions c := by
  have hcnt1 : c.count 1 = c'.count 1 := by
    have := list_count_zero_add_one c; have := list_count_zero_add_one c'; omega
  have hnat : inversionCount x + listInversions c' = inversionCount y + listInversions c := by
    rw [← listInversions_ofFn x, ← listInversions_ofFn y, hx, hy]
    simp only [listInversions_append, List.count_append, hcnt, hcnt1]; ring
  exact_mod_cast hnat

@[simp]
theorem count_zero_altList10 (m : ℕ) : (altList10 m).count 0 = m := by
  induction m <;> simp_all

@[simp]
theorem count_zero_altList01 (m : ℕ) : (altList01 m).count 0 = m := by
  induction m <;> simp_all

theorem listInversions_altList10 (m : ℕ) : listInversions (altList10 m) = m * (m + 1) / 2 := by
  have h2 : 2 * listInversions (altList10 m) = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [altList10_succ, List.cons_append, List.nil_append, listInversions_cons,
        List.count_cons, count_zero_altList10]
      simp [show (0 : ZMod 2) ≠ 1 by decide]; linarith
  omega

theorem listInversions_altList01 (m : ℕ) : listInversions (altList01 m) = m * (m - 1) / 2 := by
  have h2 : 2 * listInversions (altList01 m) = m * (m - 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [altList01_succ, List.cons_append, List.nil_append, listInversions_cons,
        count_zero_altList01, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, zero_add]
      rcases m with _ | m
      · simp
      · simp only [Nat.add_sub_cancel] at ih ⊢; linarith
  omega

theorem listInversions_altList10_eq_add (m : ℕ) :
    listInversions (altList10 m) = listInversions (altList01 m) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [altList10_succ, altList01_succ, List.cons_append, List.nil_append,
      listInversions_cons, List.count_cons, count_zero_altList10, count_zero_altList01,
      show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, show ((0 : ZMod 2) == 0) = true by decide]
    omega

@[simp]
theorem listInversions_replicate (m : ℕ) (b : ZMod 2) :
    listInversions (List.replicate m b) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [List.replicate_succ, ih, List.count_replicate,
        show (0 : ZMod 2) ≠ 1 by decide, show ((1 : ZMod 2) == 0) = false by decide]

theorem listInversions_zero_cons_replicate_one (m : ℕ) :
    listInversions (0 :: List.replicate m 1) = 0 := by simp [show (0 : ZMod 2) ≠ 1 by decide]

theorem listInversions_replicate_one_append_zero (m : ℕ) :
    listInversions (List.replicate m 1 ++ [0]) = m := by simp [show (0 : ZMod 2) ≠ 1 by decide]

theorem listInversions_one_cons_replicate_zero (m : ℕ) :
    listInversions (1 :: List.replicate m 0) = m := by simp

theorem listInversions_replicate_zero_append_one (m : ℕ) :
    listInversions (List.replicate m 0 ++ [1]) = 0 := by simp

/-- For any Type-A confusable pair `(\mathbf{x}, \mathbf{y})` with parameter $m$,
$|\mathrm{Inv}(\mathbf{x}) - \mathrm{Inv}(\mathbf{y})| = m$ (`\cite[Theorem 17]{CKNY21}`). -/
theorem abs_sub_inversionCount_of_typeAConfusable {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeAConfusable x y m) :
    inversionCount x = inversionCount y + m ∨ inversionCount y = inversionCount x + m := by
  rw [typeAConfusable_iff] at h
  rcases h with ⟨_, _, _, _, u, v, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ <;>
    have hswap := inversionCount_swap_diff_of_eq_outside hx hy (by simp) (by simp) <;>
    rw [listInversions_altList10_eq_add] at hswap <;> omega

/-- For any Type-B confusable pair `(\mathbf{x}, \mathbf{y})` with parameter $m$,
$|\mathrm{Inv}(\mathbf{x}) - \mathrm{Inv}(\mathbf{y})| = m$. -/
theorem abs_sub_inversionCount_of_typeBConfusable {n m : ℕ} {x y : Fin n → ZMod 2}
    (h : TypeBConfusable x y m) :
    inversionCount x = inversionCount y + m ∨ inversionCount y = inversionCount x + m := by
  rw [typeBConfusable_iff] at h
  rcases h with ⟨_, _, _, _, u, v, h | h | h | h⟩ <;>
    (have hswap := inversionCount_swap_diff_of_eq_outside h.1 h.2 (by simp)
       (by simp [List.count_append, List.count_replicate])
     simp only [listInversions_zero_cons_replicate_one, listInversions_replicate_one_append_zero,
       listInversions_one_cons_replicate_zero, listInversions_replicate_zero_append_one] at hswap
     omega)

private theorem periodicFree_two_le_of_subword {n P k : ℕ} {x : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 2 P) (u c v : List (ZMod 2))
    (hc_len : c.length = k) (hk : 3 ≤ k) (hx_eq : List.ofFn x = u ++ c ++ v)
    (h01 : c[0]'(by omega) ≠ c[1]'(by omega))
    (hper : ∀ i : ℕ, (hi : i + 2 < k) → c[i]'(by omega) = c[i + 2]'(by omega)) :
    k ≤ P := by
  obtain ⟨hlenx, _, _, hmid⟩ := list_ofFn_eq_append_elim hc_len hc_len hx_eq hx_eq
  refine (mem_periodicFreeBalancedWords.mp hx).2 k u.length hlenx 2 le_rfl
    ((hasPeriod_iff _ _).mpr ⟨by decide, by omega, fun i hi ↦ ?_, fun l' hl1 hl2 h1 ↦ ?_⟩)
  · rw [(hmid i (by omega) (by omega)).1, (hmid (i + 2) hi (by omega)).1]; exact hper i hi
  · obtain rfl : l' = 1 := by omega
    have hstep := h1 0 (by omega)
    rw [(hmid 0 (by omega) (by omega)).1, (hmid 1 (by omega) (by omega)).1] at hstep
    exact h01 hstep

private theorem periodicFree_one_le_of_subword {n P k : ℕ} {x : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 1 P) (u c v : List (ZMod 2))
    (hc_len : c.length = k) (hk : 2 ≤ k) (hx_eq : List.ofFn x = u ++ c ++ v)
    (hper : ∀ i : ℕ, (hi : i + 1 < k) → c[i]'(by omega) = c[i + 1]'(by omega)) :
    k ≤ P := by
  obtain ⟨hlenx, _, _, hmid⟩ := list_ofFn_eq_append_elim hc_len hc_len hx_eq hx_eq
  refine (mem_periodicFreeBalancedWords.mp hx).2 k u.length hlenx 1 le_rfl
    ((hasPeriod_iff _ _).mpr ⟨le_rfl, by omega, fun i hi ↦ ?_, fun _ _ _ ↦ by omega⟩)
  rw [(hmid i (by omega) (by omega)).1, (hmid (i + 1) hi (by omega)).1]; exact hper i hi

/-- If $\mathbf{x} \in \mathcal{R}_2^b(n, 2, P)$ and `TypeAConfusable x y m` with $2 \le m$, then
$2m \le P$. -/
theorem two_mul_le_of_typeAConfusable_of_mem_periodicFree {n P m : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 2 P) (h : TypeAConfusable x y m) (hm2 : 2 ≤ m) :
    2 * m ≤ P := by
  rw [typeAConfusable_iff] at h
  rcases h with ⟨_, _, _, _, u, v, ⟨hx_eq, _⟩ | ⟨hx_eq, _⟩⟩
  · refine periodicFree_two_le_of_subword hx u (altList10 m) v (length_altList10 m)
      (by omega) hx_eq ?_ (fun i hi ↦ ?_)
    · rw [altList10_getElem (by rw [length_altList10]; omega),
        altList10_getElem (by rw [length_altList10]; omega)]; decide
    · rw [altList10_getElem (by rw [length_altList10]; omega),
        altList10_getElem (by rw [length_altList10]; omega), show (i + 2) % 2 = i % 2 by omega]
  · refine periodicFree_two_le_of_subword hx u (altList01 m) v (length_altList01 m)
      (by omega) hx_eq ?_ (fun i hi ↦ ?_)
    · rw [altList01_getElem (by rw [length_altList01]; omega),
        altList01_getElem (by rw [length_altList01]; omega)]; decide
    · rw [altList01_getElem (by rw [length_altList01]; omega),
        altList01_getElem (by rw [length_altList01]; omega), show (i + 2) % 2 = i % 2 by omega]

/-- If $\mathbf{x} \in \mathcal{R}_2^b(n, 2, P)$ with $P \ge 2$ and `TypeAConfusable x y m`, then
$1 \le m$, $m \le P / 2$, and $m \le P$. -/
theorem le_of_typeAConfusable_of_mem_periodicFree {n P m : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 2 P) (hP : 2 ≤ P) (h : TypeAConfusable x y m) :
    1 ≤ m ∧ m ≤ P / 2 ∧ m ≤ P := by
  have hm1 : 1 ≤ m := ((typeAConfusable_iff x y m).mp h).2.2.2.1
  by_cases hm2 : 2 ≤ m
  · have := two_mul_le_of_typeAConfusable_of_mem_periodicFree hx h hm2
    exact ⟨hm1, by omega, by omega⟩
  · exact ⟨hm1, by omega, by omega⟩

/-- If $\mathbf{x} \in \mathcal{R}_2^b(n, 1, P)$ and `TypeBConfusable x y m`, then $2 \le m$ and
$m \le P$. -/
theorem le_of_typeBConfusable_of_mem_periodicFree {n P m : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 1 P) (h : TypeBConfusable x y m) :
    2 ≤ m ∧ m ≤ P := by
  rw [typeBConfusable_iff] at h
  rcases h with ⟨_, _, _, hm2, u, v, h1 | h2 | h3 | h4⟩ <;> refine ⟨hm2, ?_⟩
  · exact periodicFree_one_le_of_subword hx (u ++ [0]) (List.replicate m 1) v
      List.length_replicate hm2 (by simpa [List.append_assoc] using h1.1) fun _ _ ↦ by simp
  · exact periodicFree_one_le_of_subword hx u (List.replicate m 1) ([0] ++ v)
      List.length_replicate hm2 (by simpa [List.append_assoc] using h2.1) fun _ _ ↦ by simp
  · exact periodicFree_one_le_of_subword hx (u ++ [1]) (List.replicate m 0) v
      List.length_replicate hm2 (by simpa [List.append_assoc] using h3.1) fun _ _ ↦ by simp
  · exact periodicFree_one_le_of_subword hx u (List.replicate m 0) ([1] ++ v)
      List.length_replicate hm2 (by simpa [List.append_assoc] using h4.1) fun _ _ ↦ by simp

private theorem false_of_diff_eq_of_zmod_eq {a b m M : ℕ} (hm1 : 1 ≤ m) (hmM : m < M)
    (hdiff : a = b + m ∨ b = a + m) (hmod : (a : ZMod M) = (b : ZMod M)) : False := by
  have hmz : (m : ZMod M) = 0 := by
    rcases hdiff with rfl | rfl <;> simp_all [Nat.cast_add]
  exact absurd (Nat.le_of_dvd hm1 ((ZMod.natCast_eq_zero_iff m M).mp hmz)) (by omega)

/-- Words in $\mathcal{R}_2^b(n, 2, P)$ ($P \ge 2$) sharing the same inversion number modulo
$1 + P / 2$ are never Type-A confusable (`main.tex:665`). -/
theorem not_typeAConfusable_of_inversionCount_mod_eq {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 2 P) (hP : 2 ≤ P)
    (hmod : (inversionCount x : ZMod (1 + P / 2)) = inversionCount y) :
    ∀ m, ¬ TypeAConfusable x y m := fun m hA ↦ by
  obtain ⟨hm1, hmP2, _⟩ := le_of_typeAConfusable_of_mem_periodicFree hx hP hA
  exact false_of_diff_eq_of_zmod_eq hm1 (by omega)
    (abs_sub_inversionCount_of_typeAConfusable hA) hmod

/-- Words in $\mathcal{R}_2^b(n, 1, P)$ ($P \ge 1$) sharing the same inversion number modulo
$1 + P$ are neither Type-A-1 confusable nor Type-B confusable (`main.tex:715, 729`). -/
theorem not_typeA_one_not_typeB_of_inversionCount_mod_eq {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 1 P) (hP : 1 ≤ P)
    (hmod : (inversionCount x : ZMod (1 + P)) = inversionCount y) :
    ¬ TypeAConfusable x y 1 ∧ ∀ m, ¬ TypeBConfusable x y m :=
  ⟨fun hA ↦ false_of_diff_eq_of_zmod_eq le_rfl (by omega)
      (abs_sub_inversionCount_of_typeAConfusable hA) hmod,
    fun m hB ↦ by
      obtain ⟨hm2, hmP⟩ := le_of_typeBConfusable_of_mem_periodicFree hx hB
      exact false_of_diff_eq_of_zmod_eq (by omega) (by omega)
        (abs_sub_inversionCount_of_typeBConfusable hB) hmod⟩

/-- Words in $\mathcal{R}_2^b(n, 2, P)$ ($P \ge 2$) sharing the same inversion number modulo
$1 + P$ are neither Type-A nor Type-B confusable (`main.tex:764`). -/
theorem not_typeA_not_typeB_of_inversionCount_mod_eq {n P : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ periodicFreeBalancedWords n 2 P) (hP : 2 ≤ P)
    (hmod : (inversionCount x : ZMod (1 + P)) = inversionCount y) :
    (∀ m, ¬ TypeAConfusable x y m) ∧ (∀ m, ¬ TypeBConfusable x y m) :=
  ⟨fun m hA ↦ by
      obtain ⟨hm1, _, hmP⟩ := le_of_typeAConfusable_of_mem_periodicFree hx hP hA
      exact false_of_diff_eq_of_zmod_eq hm1 (by omega)
        (abs_sub_inversionCount_of_typeAConfusable hA) hmod,
    fun m hB ↦ by
      obtain ⟨hm2, hmP⟩ := le_of_typeBConfusable_of_mem_periodicFree
        (periodicFreeBalancedWords_anti_l (by decide) hx) hB
      exact false_of_diff_eq_of_zmod_eq (by omega) (by omega)
        (abs_sub_inversionCount_of_typeBConfusable hB) hmod⟩

end Papers.arxiv_2207_00832
