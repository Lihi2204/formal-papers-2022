module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11357.Preliminaries
public import Mathlib.Data.EReal.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Quantitative Extremal Bounds of Erdős and Freud (`Theorem A`)

This module formalizes the two precise quantitative estimations of `Theorem A` (Erdős–Freud 1984)
quoted in Jin-Hui Fang and Csaba Sándor, *"On disjoint sets"* (`arXiv:2208.11357v1`), all under
standard Lean axioms:

1. **Part `1.1`**: For every function `H` with `limsup_{x → ∞} H(x) = ∞`, there exist infinite
   disjoint difference sets `A, B ⊆ ℕ` satisfying `A(x) * B(x) ≥ 2 * x - H(x)` for infinitely many
   values of `x`. We provide variants for `H : ℕ → ℝ` (`theoremA_1_1`, `theoremA_1_1_limsup`),
   `H : ℝ → ℝ` with real `x` (`theoremA_1_1_real`), and `H : ℝ → ℝ` with `H(x) → ∞` at integer
   values (`theoremA_1_1_tendsto`).
2. **Part `1.2`**: Optimality of `1.1`: for every disjoint difference pair `A, B ⊆ ℕ`,
   `A(x) * B(x) - 2 * x → -∞` as `x → ∞` (`theoremA_1_2`, `theoremA_1_2_nat`).
3. **Bundled `Theorem A`**: combines `Set.AreDisjointDiffSets.erdosFreudSP_le_two`, part `1.1`,
   and part `1.2` (`theorem_A`).

## Main declarations

- `Papers.arxiv_2208_11357.theoremA_1_1`: integer-sequence version of `Theorem A`, part `1.1`.
- `Papers.arxiv_2208_11357.theoremA_1_1_limsup`: `EReal` `limsup = ⊤` version of `Theorem A`,
  part `1.1`.
- `Papers.arxiv_2208_11357.theoremA_1_1_real`: real-variable version of `Theorem A`, part `1.1`.
- `Papers.arxiv_2208_11357.theoremA_1_1_tendsto`: diverging real-function version giving
  infinitely many integer `n : ℕ`.
- `Papers.arxiv_2208_11357.theoremA_1_2_nat`, `Papers.arxiv_2208_11357.theoremA_1_2`:
  `Theorem A`, part `1.2` (`A(x) * B(x) - 2 * x → -∞`).
- `Papers.arxiv_2208_11357.theorem_A`: combined `Theorem A` statement.

## Source correspondence

Corresponds to `Theorem A`, parts `1.1` and `1.2` (Section 1, lines 255–263) of
`main.tex`.

## Formalization Notes

None for the statements formalized in this module. (As noted in `README.md#formalization-notes` §3,
`main.tex` line
255 attributes `Theorem A` to `\cite[Theorem 1]{Erdos2}` rather than `\cite[Theorem 1]{Erdos1}`.)
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

/-! ### 1. Mixed-radix construction for Theorem A, part 1.1 -/

section TheoremA11

private lemma mixedRadixProd_congr_lt {m₁ m₂ : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, m₁ i = m₂ i) :
    Nat.mixedRadixProd m₁ k = Nat.mixedRadixProd m₂ k := by
  simp only [Nat.mixedRadixProd_def]
  exact Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

private lemma mixedRadixEvenPrefixMax_congr_lt {m₁ m₂ : ℕ → ℕ} {s : ℕ}
    (h : ∀ i < 2 * s - 1, m₁ i = m₂ i) :
    Nat.mixedRadixEvenPrefixMax m₁ s = Nat.mixedRadixEvenPrefixMax m₂ s := by
  simp only [Nat.mixedRadixEvenPrefixMax_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i < s := Finset.mem_range.mp hi
  have h1 : m₁ (2 * i) = m₂ (2 * i) := h (2 * i) (by omega)
  have h2 : Nat.mixedRadixProd m₁ (2 * i) = Nat.mixedRadixProd m₂ (2 * i) :=
    mixedRadixProd_congr_lt fun j hj ↦ h j (by omega)
  rw [h1, h2]

private lemma prod_even_mul_prod_odd_eq (m : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.range k, m (2 * i)) * (∏ i ∈ Finset.range k, m (2 * i + 1)) =
      Nat.mixedRadixProd m (2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.mixedRadixProd_succ, Nat.mixedRadixProd_succ, ← ih]
    ring

private def erdosFreudRadixStep (stepX : ℕ → ℕ → ℕ) (j : ℕ) (rec : ∀ i < j, ℕ) : ℕ :=
  if j % 2 = 0 then 2
  else
    let k : ℕ := j / 2
    let prev : ℕ → ℕ := fun i ↦ if hi : i < j then rec i hi else 0
    let N : ℕ := Nat.mixedRadixEvenPrefixMax prev (k + 1)
    let P : ℕ := Nat.mixedRadixProd prev (2 * k + 1)
    (stepX N P - N) / P

private def erdosFreudRadix (stepX : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf (erdosFreudRadixStep stepX)

private lemma erdosFreudRadix_even (stepX : ℕ → ℕ → ℕ) (k : ℕ) :
    erdosFreudRadix stepX (2 * k) = 2 := by
  rw [erdosFreudRadix, WellFounded.fix_eq, erdosFreudRadixStep]
  simp

private lemma erdosFreudRadix_odd (stepX : ℕ → ℕ → ℕ) (k : ℕ) :
    erdosFreudRadix stepX (2 * k + 1) =
      (stepX (Nat.mixedRadixEvenPrefixMax (erdosFreudRadix stepX) (k + 1))
          (Nat.mixedRadixProd (erdosFreudRadix stepX) (2 * k + 1)) -
        Nat.mixedRadixEvenPrefixMax (erdosFreudRadix stepX) (k + 1)) /
        Nat.mixedRadixProd (erdosFreudRadix stepX) (2 * k + 1) := by
  rw [erdosFreudRadix, WellFounded.fix_eq, erdosFreudRadixStep]
  split_ifs with h
  · omega
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hcongr : ∀ i < 2 * k + 1,
        (if hi : i < 2 * k + 1 then
          WellFounded.fix Nat.lt_wfRel.wf (erdosFreudRadixStep stepX) i else 0) =
          erdosFreudRadix stepX i := fun i hi ↦ by
      rw [dite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
      rfl
    dsimp only
    rw [hdiv, mixedRadixEvenPrefixMax_congr_lt (s := k + 1) fun i hi ↦ hcongr i (by omega),
      mixedRadixProd_congr_lt hcongr]
    rfl

private lemma erdosFreudRadix_ge_two {stepX : ℕ → ℕ → ℕ}
    (hstep : ∀ N P, N + 2 * P ≤ stepX N P) :
    ∀ j : ℕ, 2 ≤ erdosFreudRadix stepX j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, erdosFreudRadix_even]
    · have hP_pos : 0 < Nat.mixedRadixProd (erdosFreudRadix stepX) (2 * k + 1) :=
        Nat.mixedRadixProd_pos fun i hi ↦ lt_of_lt_of_le zero_lt_two (ih i hi)
      have hge := hstep (Nat.mixedRadixEvenPrefixMax (erdosFreudRadix stepX) (k + 1))
        (Nat.mixedRadixProd (erdosFreudRadix stepX) (2 * k + 1))
      rw [erdosFreudRadix_odd, Nat.le_div_iff_mul_le hP_pos]
      omega

private lemma mixedRadix_step_estimate {stepX : ℕ → ℕ → ℕ}
    (hstep : ∀ N P, N + 2 * P ≤ stepX N P) :
    let m : ℕ → ℕ := erdosFreudRadix stepX
    let x : ℕ → ℕ := fun k ↦
      stepX (Nat.mixedRadixEvenPrefixMax m (k + 1)) (Nat.mixedRadixProd m (2 * k + 1))
    (∀ i, 2 ≤ m i) ∧ StrictMono x ∧ (∀ k, 0 < x k) ∧
      ∀ k, 2 * x k <
        (Set.mixedRadixEvenSet m).natCount (x k) * (Set.mixedRadixOddSet m).natCount (x k) +
          4 * Nat.mixedRadixProd m (2 * k + 1) := by
  intro m x
  have hm : ∀ i, 2 ≤ m i := erdosFreudRadix_ge_two hstep
  have hm_pos : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le zero_lt_two (hm i)
  have hbounds : ∀ k : ℕ,
      Nat.mixedRadixEvenPrefixMax m (k + 1) + Nat.mixedRadixProd m (2 * (k + 1)) ≤ x k ∧
      x k < Nat.mixedRadixEvenPrefixMax m (k + 1) + Nat.mixedRadixProd m (2 * (k + 1)) +
        Nat.mixedRadixProd m (2 * k + 1) := by
    intro k
    let N : ℕ := Nat.mixedRadixEvenPrefixMax m (k + 1)
    let P : ℕ := Nat.mixedRadixProd m (2 * k + 1)
    have hP_pos : 0 < P := Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
    have hx_ge : N + 2 * P ≤ x k := hstep N P
    have hm_odd : m (2 * k + 1) = (x k - N) / P := erdosFreudRadix_odd stepX k
    have hP2_eq : Nat.mixedRadixProd m (2 * (k + 1)) = P * m (2 * k + 1) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.mixedRadixProd_succ]
    have hmul_le : P * ((x k - N) / P) ≤ x k - N := Nat.mul_div_le (x k - N) P
    have hlt_add : x k - N < ((x k - N) / P) * P + P := Nat.lt_div_mul_add hP_pos
    rw [← hm_odd] at hmul_le hlt_add
    rw [mul_comm (m (2 * k + 1)) P] at hlt_add
    rw [hP2_eq]
    dsimp only [N, P] at hx_ge hmul_le hlt_add ⊢
    omega
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun k ↦ by
    have hk_ub := (hbounds k).2
    have hN_lt : Nat.mixedRadixEvenPrefixMax m (k + 1) < Nat.mixedRadixProd m (2 * k + 1) := by
      simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
        Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm (Nat.succ_pos k)
    have hP2_ge : 2 * Nat.mixedRadixProd m (2 * k + 1) ≤ Nat.mixedRadixProd m (2 * (k + 1)) := by
      conv_rhs => rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.mixedRadixProd_succ]
      calc 2 * Nat.mixedRadixProd m (2 * k + 1)
          = Nat.mixedRadixProd m (2 * k + 1) * 2 := mul_comm _ _
        _ ≤ Nat.mixedRadixProd m (2 * k + 1) * m (2 * k + 1) :=
            Nat.mul_le_mul_left _ (hm (2 * k + 1))
    have hP3_eq : Nat.mixedRadixProd m (2 * (k + 1) + 1) =
        2 * Nat.mixedRadixProd m (2 * (k + 1)) := by
      rw [Nat.mixedRadixProd_succ]
      dsimp only [m]
      rw [erdosFreudRadix_even, mul_comm]
    have hnext_ge : Nat.mixedRadixEvenPrefixMax m (k + 2) +
        2 * Nat.mixedRadixProd m (2 * (k + 1) + 1) ≤ x (k + 1) :=
      hstep (Nat.mixedRadixEvenPrefixMax m (k + 2)) (Nat.mixedRadixProd m (2 * (k + 1) + 1))
    have hP3_pos : 0 < Nat.mixedRadixProd m (2 * (k + 1) + 1) :=
      Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
    omega
  have hx_pos : ∀ k, 0 < x k := fun k ↦ by
    have hP_pos : 0 < Nat.mixedRadixProd m (2 * k + 1) :=
      Nat.mixedRadixProd_pos fun i _ ↦ hm_pos i
    have hx_ge := hstep (Nat.mixedRadixEvenPrefixMax m (k + 1))
      (Nat.mixedRadixProd m (2 * k + 1))
    change Nat.mixedRadixEvenPrefixMax m (k + 1) +
      2 * Nat.mixedRadixProd m (2 * k + 1) ≤ x k at hx_ge
    omega
  refine ⟨hm, hx_mono, hx_pos, fun k ↦ ?_⟩
  let y : ℕ := Nat.mixedRadixEvenPrefixMax m (k + 1) + Nat.mixedRadixProd m (2 * (k + 1))
  have hy_le : y ≤ x k := (hbounds k).1
  have hA_eq : (Set.mixedRadixEvenSet m).natCount y =
      2 * ∏ i ∈ Finset.range (k + 1), m (2 * i) :=
    Set.natCount_mixedRadixEvenSet_prefixMax_add_prod hm (k + 1)
  have hB_eq : (Set.mixedRadixOddSet m).natCount y =
      ∏ i ∈ Finset.range (k + 1), m (2 * i + 1) :=
    Set.natCount_mixedRadixOddSet_prefixMax_add_prod hm (k + 1)
  have hprod_y : (Set.mixedRadixEvenSet m).natCount y * (Set.mixedRadixOddSet m).natCount y =
      2 * Nat.mixedRadixProd m (2 * (k + 1)) := by
    rw [hA_eq, hB_eq, mul_assoc, prod_even_mul_prod_odd_eq]
  have hprod_le : 2 * Nat.mixedRadixProd m (2 * (k + 1)) ≤
      (Set.mixedRadixEvenSet m).natCount (x k) * (Set.mixedRadixOddSet m).natCount (x k) :=
    hprod_y ▸ Nat.mul_le_mul ((Set.mixedRadixEvenSet m).natCount_mono hy_le)
      ((Set.mixedRadixOddSet m).natCount_mono hy_le)
  have hN_lt : Nat.mixedRadixEvenPrefixMax m (k + 1) < Nat.mixedRadixProd m (2 * k + 1) := by
    simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using
      Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm (Nat.succ_pos k)
  have hk_ub := (hbounds k).2
  omega

/-- **Theorem A, part `1.1` (integer sequence form)**: for every function `H : ℕ → ℝ` satisfying
`∀ M : ℝ, ∃ᶠ n : ℕ in Filter.atTop, M ≤ H n` (i.e., `limsup_{n → ∞} H(n) = ∞`), there exist
infinite disjoint difference sets `A, B ⊆ ℕ` such that `2 * n - H n ≤ A(n) * B(n)` for infinitely
many `n : ℕ`. -/
theorem theoremA_1_1 {H : ℕ → ℝ}
    (hH : ∀ M : ℝ, ∃ᶠ n : ℕ in Filter.atTop, M ≤ H n) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      ∃ᶠ n : ℕ in Filter.atTop, 2 * (n : ℝ) - H n ≤ (A.realCount n * B.realCount n : ℝ) := by
  let hex : ∀ N P : ℕ, ∃ n ≥ N + 2 * P, (4 * (P : ℝ)) ≤ H n := fun N P ↦
    Filter.frequently_atTop.mp (hH (4 * (P : ℝ))) (N + 2 * P)
  let stepX : ℕ → ℕ → ℕ := fun N P ↦ by classical exact Nat.find (hex N P)
  have hstep : ∀ N P : ℕ, N + 2 * P ≤ stepX N P := fun N P ↦ by
    classical exact (Nat.find_spec (hex N P)).1
  have hH_ge : ∀ N P : ℕ, (4 * (P : ℝ)) ≤ H (stepX N P) := fun N P ↦ by
    classical exact (Nat.find_spec (hex N P)).2
  obtain ⟨hm, hx_mono, _, hx_est⟩ := mixedRadix_step_estimate hstep
  let m : ℕ → ℕ := erdosFreudRadix stepX
  let A : Set ℕ := Set.mixedRadixEvenSet m
  let B : Set ℕ := Set.mixedRadixOddSet m
  let x : ℕ → ℕ := fun k ↦
    stepX (Nat.mixedRadixEvenPrefixMax m (k + 1)) (Nat.mixedRadixProd m (2 * k + 1))
  refine ⟨A, B, Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet hm,
    Set.mixedRadixEvenSet_infinite hm, Set.mixedRadixOddSet_infinite hm, ?_⟩
  rw [Filter.frequently_atTop]
  intro M
  refine ⟨x M, hx_mono.id_le M, ?_⟩
  have hnat : 2 * x M ≤ A.natCount (x M) * B.natCount (x M) +
      4 * Nat.mixedRadixProd m (2 * M + 1) := (hx_est M).le
  have hreal : 2 * (x M : ℝ) ≤ (A.realCount (x M) * B.realCount (x M) : ℝ) +
      4 * (Nat.mixedRadixProd m (2 * M + 1) : ℝ) := by
    rw [Set.realCount_natCast, Set.realCount_natCast]
    exact_mod_cast hnat
  have hH_M : 4 * (Nat.mixedRadixProd m (2 * M + 1) : ℝ) ≤ H (x M) :=
    hH_ge (Nat.mixedRadixEvenPrefixMax m (M + 1)) (Nat.mixedRadixProd m (2 * M + 1))
  linarith

/-- **Theorem A, part `1.1` (`EReal` `limsup = ⊤` form)**: for every `H : ℕ → ℝ` with
`Filter.limsup (fun n ↦ (H n : EReal)) Filter.atTop = ⊤`, there exist infinite disjoint difference
sets `A, B ⊆ ℕ` satisfying `2 * n - H n ≤ A(n) * B(n)` for infinitely many `n : ℕ`. -/
theorem theoremA_1_1_limsup {H : ℕ → ℝ}
    (hH : Filter.limsup (fun n : ℕ ↦ (H n : EReal)) Filter.atTop = ⊤) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      ∃ᶠ n : ℕ in Filter.atTop, 2 * (n : ℝ) - H n ≤ (A.realCount n * B.realCount n : ℝ) := by
  refine theoremA_1_1 fun M ↦ ?_
  have h1 : (M : EReal) < Filter.limsup (fun n : ℕ ↦ (H n : EReal)) Filter.atTop := by
    rw [hH]
    exact EReal.coe_lt_top M
  have hcb : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun n : ℕ ↦ (H n : EReal)) :=
    (Filter.isBoundedUnder_of
      (⟨⊥, fun _ ↦ bot_le⟩ : ∃ x : EReal, ∀ n, x ≤ (H n : EReal))).isCobounded_le
  exact (Filter.frequently_lt_of_lt_limsup hcb h1).mono fun _ hn ↦ by exact_mod_cast hn.le

/-- **Theorem A, part `1.1` (real-variable form)**: for every `H : ℝ → ℝ` satisfying
`∀ M : ℝ, ∃ᶠ r : ℝ in Filter.atTop, M ≤ H r`, there exist infinite disjoint difference sets
`A, B ⊆ ℕ` satisfying `2 * r - H r ≤ A(r) * B(r)` for arbitrarily large `r : ℝ`. -/
theorem theoremA_1_1_real {H : ℝ → ℝ}
    (hH : ∀ M : ℝ, ∃ᶠ r : ℝ in Filter.atTop, M ≤ H r) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      ∃ᶠ r : ℝ in Filter.atTop, 2 * r - H r ≤ (A.realCount r * B.realCount r : ℝ) := by
  let hex : ∀ N P : ℕ, ∃ r : ℝ, ((N + 2 * P : ℕ) : ℝ) ≤ r ∧ (4 * (P : ℝ) + 2 : ℝ) ≤ H r :=
    fun N P ↦ (Filter.frequently_atTop.mp (hH (4 * (P : ℝ) + 2))) ((N + 2 * P : ℕ) : ℝ)
  let chooseR : ℕ → ℕ → ℝ := fun N P ↦ by classical exact Classical.choose (hex N P)
  have hR_ge : ∀ N P : ℕ, ((N + 2 * P : ℕ) : ℝ) ≤ chooseR N P := fun N P ↦ by
    classical exact (Classical.choose_spec (hex N P)).1
  have hR_H : ∀ N P : ℕ, (4 * (P : ℝ) + 2 : ℝ) ≤ H (chooseR N P) := fun N P ↦ by
    classical exact (Classical.choose_spec (hex N P)).2
  let stepX : ℕ → ℕ → ℕ := fun N P ↦ ⌊chooseR N P⌋₊
  have hstep : ∀ N P : ℕ, N + 2 * P ≤ stepX N P := fun N P ↦
    Nat.le_floor (hR_ge N P)
  obtain ⟨hm, hx_mono, _, hx_est⟩ := mixedRadix_step_estimate hstep
  let m : ℕ → ℕ := erdosFreudRadix stepX
  let A : Set ℕ := Set.mixedRadixEvenSet m
  let B : Set ℕ := Set.mixedRadixOddSet m
  let x : ℕ → ℕ := fun k ↦
    stepX (Nat.mixedRadixEvenPrefixMax m (k + 1)) (Nat.mixedRadixProd m (2 * k + 1))
  let rSeq : ℕ → ℝ := fun k ↦
    chooseR (Nat.mixedRadixEvenPrefixMax m (k + 1)) (Nat.mixedRadixProd m (2 * k + 1))
  refine ⟨A, B, Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet hm,
    Set.mixedRadixEvenSet_infinite hm, Set.mixedRadixOddSet_infinite hm, ?_⟩
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨K, hK⟩ := exists_nat_ge M
  refine ⟨rSeq K, ?_, ?_⟩
  · have hK_le : (K : ℝ) ≤ (x K : ℝ) := by exact_mod_cast hx_mono.id_le K
    have hx_le : (x K : ℝ) ≤ rSeq K :=
      Nat.floor_le ((Nat.cast_nonneg _).trans
        (hR_ge (Nat.mixedRadixEvenPrefixMax m (K + 1)) (Nat.mixedRadixProd m (2 * K + 1))))
    exact hK.trans (hK_le.trans hx_le)
  · have hr0 : 0 ≤ rSeq K := (Nat.cast_nonneg _).trans
      (hR_ge (Nat.mixedRadixEvenPrefixMax m (K + 1)) (Nat.mixedRadixProd m (2 * K + 1)))
    have hfl : rSeq K < (x K : ℝ) + 1 := Nat.lt_floor_add_one (rSeq K)
    have hnat : 2 * x K ≤ A.natCount (x K) * B.natCount (x K) +
        4 * Nat.mixedRadixProd m (2 * K + 1) := (hx_est K).le
    have hreal : 2 * (x K : ℝ) ≤ (A.natCount (x K) * B.natCount (x K) : ℝ) +
        4 * (Nat.mixedRadixProd m (2 * K + 1) : ℝ) := by exact_mod_cast hnat
    have hA_eq : A.realCount (rSeq K) = A.natCount (x K) := A.realCount_eq_natCount_floor hr0
    have hB_eq : B.realCount (rSeq K) = B.natCount (x K) := B.realCount_eq_natCount_floor hr0
    have hH_K : 4 * (Nat.mixedRadixProd m (2 * K + 1) : ℝ) + 2 ≤ H (rSeq K) :=
      hR_H (Nat.mixedRadixEvenPrefixMax m (K + 1)) (Nat.mixedRadixProd m (2 * K + 1))
    rw [hA_eq, hB_eq]
    linarith

/-- **Theorem A, part `1.1` (diverging real function, integer evaluations)**: if `H : ℝ → ℝ`
satisfies `H x → ∞` as `x → ∞`, then there exist infinite disjoint difference sets `A, B ⊆ ℕ`
such that `2 * n - H n ≤ A(n) * B(n)` for infinitely many `n : ℕ`. -/
theorem theoremA_1_1_tendsto {H : ℝ → ℝ} (hH : Filter.Tendsto H Filter.atTop Filter.atTop) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      ∃ᶠ n : ℕ in Filter.atTop, 2 * (n : ℝ) - H n ≤ (A.realCount n * B.realCount n : ℝ) := by
  refine theoremA_1_1 (H := fun n : ℕ ↦ H (n : ℝ)) fun M ↦ ?_
  have hev : ∀ᶠ n : ℕ in Filter.atTop, M ≤ H (n : ℝ) :=
    (hH.comp tendsto_natCast_atTop_atTop) (Filter.Ici_mem_atTop M)
  exact hev.frequently

end TheoremA11

/-! ### 2. Divergence `A(x) * B(x) - 2 * x → -∞` (Theorem A, part 1.2) -/

section TheoremA12

private lemma natCount_mul_add_le_two_mul_eventually {A B : Set ℕ}
    (hAB : A.AreDisjointDiffSets B) (M : ℕ) :
    ∀ᶠ X : ℕ in Filter.atTop, A.natCount X * B.natCount X + M ≤ 2 * X := by
  have hfinite : ∀ {P Q : Set ℕ}, P.AreDisjointDiffSets Q → P.Finite →
      ∀ᶠ X : ℕ in Filter.atTop, P.natCount X * Q.natCount X + M ≤ 2 * X := by
    intro P Q hPQ hP_fin
    let B₀ : ℕ := hP_fin.toFinset.sup id
    rw [Filter.eventually_atTop]
    refine ⟨B₀ + M + 1, fun X hX ↦ ?_⟩
    have hsubP : P ∩ Set.Iic X ⊆ P ∩ Set.Icc 0 B₀ := by
      rintro a ⟨haP, _⟩
      exact ⟨haP, Nat.zero_le a, Finset.le_sup (f := id) (hP_fin.mem_toFinset.mpr haP)⟩
    have hsubQ : Q ∩ Set.Iic X ⊆ Q ∩ Set.Icc 0 X := fun b ⟨hbQ, hbX⟩ ↦ ⟨hbQ, Nat.zero_le b, hbX⟩
    have hle := hPQ.ncard_mul_ncard_le_of_sum_Icc hsubP hsubQ (Nat.zero_le B₀) (Nat.zero_le X)
    rw [← Set.natCount_def, ← Set.natCount_def] at hle
    omega
  by_cases hA_fin : A.Finite
  · exact hfinite hAB hA_fin
  · by_cases hB_fin : B.Finite
    · refine (hfinite hAB.symm hB_fin).mono fun X hX ↦ ?_
      rw [mul_comm] at hX
      exact hX
    · have hA_inf : A.Infinite := hA_fin
      have hB_inf : B.Infinite := hB_fin
      by_contra hnot
      rw [Filter.not_eventually, Filter.frequently_atTop] at hnot
      have hB_lim : Filter.Tendsto B.natCount Filter.atTop Filter.atTop := by
        have ht := (Set.tendsto_realCount_atTop_iff_infinite.mpr hB_inf).comp
          tendsto_natCast_atTop_atTop
        simpa only [Function.comp_def, Set.realCount_natCast] using ht
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hB_lim (Filter.Ici_mem_atTop (2 * M + 3)))
      obtain ⟨a, haA, ha_gt⟩ := hA_inf.exists_gt (max N₀ 0)
      have ha_ge1 : 1 ≤ a := by omega
      have hN₀_le_a : N₀ ≤ a := by omega
      have hBa_ge : 2 * M + 3 ≤ B.natCount a :=
        (hN₀ N₀ le_rfl).trans (B.natCount_mono hN₀_le_a)
      obtain ⟨X, hXa, hbad⟩ := hnot (2 * a)
      have hmiss_eq : missingSumCount A B X = 2 * X + 1 - A.natCount X * B.natCount X :=
        missingSumCount_eq_sub hAB X
      have hmiss_le : missingSumCount A B X ≤ M := by omega
      have hhi := realCount_mul_le_add_missing hAB (X := X) (y := (a : ℝ))
        (Nat.cast_nonneg a) (by exact_mod_cast hXa)
      have hlo := realCount_mul_ge_sub_missing hAB (X := X) (y := ((a - 1 : ℕ) : ℝ))
        (Nat.cast_nonneg (a - 1)) (by exact_mod_cast (by omega : a - 1 ≤ X))
      rw [Set.realCount_natCast, Set.realCount_natCast] at hhi hlo
      have hhi_nat : A.natCount a * B.natCount a ≤ a + missingSumCount A B X + 1 := by
        exact_mod_cast (by exact_mod_cast hhi :
          ((A.natCount a * B.natCount a : ℕ) : ℝ) ≤ ((a + missingSumCount A B X + 1 : ℕ) : ℝ))
      have hlo_nat : a - 1 ≤ A.natCount (a - 1) * B.natCount (a - 1) + missingSumCount A B X := by
        have hlo' : ((a - 1 : ℕ) : ℝ) ≤
            ((A.natCount (a - 1) * B.natCount (a - 1) + missingSumCount A B X : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast hlo'
      have hAa_eq : A.natCount a = A.natCount (a - 1) + 1 := by
        rw [Set.natCount_def, Set.natCount_def]
        have hins : A ∩ Set.Iic a = insert a (A ∩ Set.Iic (a - 1)) := by
          ext k
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_insert_iff]
          constructor
          · rintro ⟨hkA, hka⟩
            rcases eq_or_lt_of_le hka with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hkA, by omega⟩
          · rintro (rfl | ⟨hkA, hka⟩)
            · exact ⟨haA, le_rfl⟩
            · exact ⟨hkA, by omega⟩
        have hnotmem : a ∉ A ∩ Set.Iic (a - 1) := by
          simp only [Set.mem_inter_iff, Set.mem_Iic]
          omega
        rw [hins, Set.ncard_insert_of_notMem hnotmem ((Set.finite_Iic (a - 1)).inter_of_right A)]
      have hB_mono : B.natCount (a - 1) ≤ B.natCount a := B.natCount_mono (by omega)
      have hprod_step : A.natCount (a - 1) * B.natCount (a - 1) + B.natCount a ≤
          A.natCount a * B.natCount a := by
        rw [hAa_eq, add_mul, one_mul]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hB_mono) _
      omega

/-- **Theorem A, part `1.2` (natural-number threshold form)**: for any disjoint difference sets
`A, B ⊆ ℕ`, `A.natCount n * B.natCount n - 2 * n → -∞` as `n → ∞`. -/
theorem theoremA_1_2_nat {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) :
    Filter.Tendsto (fun n : ℕ ↦ (A.natCount n * B.natCount n : ℝ) - 2 * (n : ℝ))
      Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro C
  let M : ℕ := ⌈max (-C) 0⌉₊
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (natCount_mul_add_le_two_mul_eventually hAB M)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : ((A.natCount n * B.natCount n + M : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by
    exact_mod_cast hN n hn
  have hCM : -C ≤ (M : ℝ) := (le_max_left (-C) 0).trans (Nat.le_ceil (max (-C) 0))
  push_cast at hle
  linarith

/-- **Theorem A, part `1.2`**: for any disjoint difference sets `A, B ⊆ ℕ`,
`A.realCount x * B.realCount x - 2 * x → -∞` as `x → ∞`. -/
theorem theoremA_1_2 {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B) :
    Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - 2 * x)
      Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro C
  let M : ℕ := ⌈max (-C) 0⌉₊
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (natCount_mul_add_le_two_mul_eventually hAB M)
  refine ⟨(N : ℝ), fun x hx ↦ ?_⟩
  have hx0 : 0 ≤ x := (Nat.cast_nonneg N).trans hx
  have hN_le : N ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hle : ((A.natCount ⌊x⌋₊ * B.natCount ⌊x⌋₊ + M : ℕ) : ℝ) ≤ ((2 * ⌊x⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast hN ⌊x⌋₊ hN_le
  have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hCM : -C ≤ (M : ℝ) := (le_max_left (-C) 0).trans (Nat.le_ceil (max (-C) 0))
  rw [A.realCount_eq_natCount_floor hx0, B.realCount_eq_natCount_floor hx0]
  push_cast at hle
  linarith

end TheoremA12

/-! ### 3. Bundled Theorem A -/

section BundledTheoremA

/-- Combined **Theorem A** (Erdős–Freud 1984): for disjoint difference sets `A, B ⊆ ℕ`,
`Set.erdosFreudSP A B ≤ 2` and `A(x) * B(x) - 2 * x → -∞`; moreover, for every `H : ℕ → ℝ`
unbounded above (`∀ M : ℝ, ∃ᶠ n in atTop, M ≤ H n`), there exist infinite disjoint difference sets
`A, B ⊆ ℕ` with `2 * n - H n ≤ A(n) * B(n)` for infinitely many `n : ℕ`. -/
theorem theorem_A :
    (∀ ⦃A B : Set ℕ⦄, A.AreDisjointDiffSets B →
      Set.erdosFreudSP A B ≤ 2 ∧
        Filter.Tendsto (fun x : ℝ ↦ (A.realCount x * B.realCount x : ℝ) - 2 * x)
          Filter.atTop Filter.atBot) ∧
      (∀ H : ℕ → ℝ, (∀ M : ℝ, ∃ᶠ n : ℕ in Filter.atTop, M ≤ H n) →
        ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
          ∃ᶠ n : ℕ in Filter.atTop, 2 * (n : ℝ) - H n ≤ (A.realCount n * B.realCount n : ℝ)) :=
  ⟨fun _ _ hAB ↦ ⟨hAB.erdosFreudSP_le_two, theoremA_1_2 hAB⟩, fun _ hH ↦ theoremA_1_1 hH⟩

end BundledTheoremA

end Papers.arxiv_2208_11357
