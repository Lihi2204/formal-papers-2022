module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11357.Proposition3
public import Papers.arxiv_2208_11357.Theorem1

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Super-Exponential Threshold Necessity and Characterization (`Theorem 2`)

This module completes the formalization of `Theorem 2` from Jin-Hui Fang and Csaba Sándor,
*"On disjoint sets"* (`arXiv:2208.11357`), proving that any sequence `{x_n}` with
`x_{n+1} ≥ 2 * x_n` eventually and `A(x_n) * B(x_n) / x_n → 2` must satisfy
`x_{n+1} / x_n → ∞` (`theorem2_i`), combining this with `theorem2_ii` into the exact
characterization `theorem2_iff`, bundling `Theorem 1` (`theorem1`), and recording a joint
non-vacuity witness along `x n = (n + 3)!` (`nonvacuity_extremal_pair`), all in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2208_11357.theorem2_i`: super-exponential growth `x (n + 1) / x n → ∞` when
  `2 * x n ≤ x (n + 1)` eventually and `A(x n) * B(x n) / x n → 2` for disjoint `A, B ⊆ ℕ`.
- `Papers.arxiv_2208_11357.theorem2_iff`: equivalence between realizability by disjoint
  difference sets with `A(x n) * B(x n) / x n → 2` and `x (n + 1) / x n → ∞` under
  `∀ᶠ n, 2 * x n ≤ x (n + 1)`.
- `Papers.arxiv_2208_11357.theorem1`: bundled form of `SP = 2` together with parts (i)–(iii)
  from `Papers.arxiv_2208_11357.Theorem1`.
- `Papers.arxiv_2208_11357.nonvacuity_extremal_pair`: joint inhabitation of all hypotheses of
  `theorem1` and `theorem2_i` by infinite disjoint difference sets along `x n = (n + 3)!`.

## Source correspondence

Corresponds to `Theorem 1` (Section 1, lines 269–282), `Theorem 2(i)` (Section 1, lines 286–288),
the characterization sentence (Section 1, line 284), and `Proof of Theorem 2(i)` (Section 2,
lines 460–466) of `main.tex`.

## Formalization Notes

None for the statements formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

section Theorem2

/-- **Theorem 2(i)**: if `A, B ⊆ ℕ` have disjoint difference sets and `x : ℕ → ℕ` is a strictly
increasing positive sequence with `2 * x n ≤ x (n + 1)` eventually such that
`(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) → 2`, then
`(x (n + 1) : ℝ) / (x n : ℝ) → ∞` as `n → ∞`. -/
theorem theorem2_i {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (h2x : ∀ᶠ n in Filter.atTop, 2 * x n ≤ x (n + 1))
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop Filter.atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨C, hC⟩ := hnot
  let M : ℝ := max C 3
  have hM3 : 3 ≤ M := le_max_right C 3
  have hM_pos : 0 < M := by linarith
  have hc₁ : 0 < 1 / M := one_div_pos.mpr hM_pos
  have hc₁₂ : 1 / M < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hc₂ : (1 / 2 : ℝ) < 1 := by norm_num
  let x' : ℕ → ℕ := fun n ↦ x (n + 1)
  have hx'_mono : StrictMono x' := fun a b hab ↦ hx_mono (Nat.add_lt_add_right hab 1)
  have hx'_pos : ∀ n, 0 < x' n := fun n ↦ hx_pos (n + 1)
  have hlim' : Filter.Tendsto
      (fun n ↦ (A.realCount (x' n) * B.realCount (x' n) : ℝ) / (x' n : ℝ))
      Filter.atTop (nhds 2) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have huni := theorem1_i hAB hx'_mono hx'_pos hlim' hc₁ hc₁₂ hc₂ (1 / 2) (by norm_num)
  have hlim_near : ∀ᶠ n in Filter.atTop,
      |(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) - 2| < 1 / 2 := by
    simpa [Real.dist_eq] using hlim (Metric.ball_mem_nhds 2 (by norm_num))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (huni.and (h2x.and hlim_near))
  obtain ⟨n, hnN, hn_lt⟩ := hC N
  obtain ⟨hn_uni, hn_2x, hn_near⟩ := hN n hnN
  have hxn_pos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  have hn_le_M : (x (n + 1) : ℝ) / (x n : ℝ) ≤ M := hn_lt.le.trans (le_max_left C 3)
  have hlo : (1 / M) * (x' n : ℝ) ≤ (x n : ℝ) := by
    dsimp only [x']
    rw [one_div_mul_eq_div, div_le_iff₀ hM_pos]
    calc (x (n + 1) : ℝ)
        = ((x (n + 1) : ℝ) / (x n : ℝ)) * (x n : ℝ) := (div_mul_cancel₀ _ hxn_pos.ne').symm
      _ ≤ M * (x n : ℝ) := mul_le_mul_of_nonneg_right hn_le_M hxn_pos.le
      _ = (x n : ℝ) * M := mul_comm _ _
  have hhi : (x n : ℝ) ≤ (1 / 2 : ℝ) * (x' n : ℝ) := by
    dsimp only [x']
    have h2xR : 2 * (x n : ℝ) ≤ (x (n + 1) : ℝ) := by exact_mod_cast hn_2x
    linarith
  have hbad := hn_uni (x n : ℝ) hlo hhi
  rw [Set.realCount_natCast] at hbad hn_near
  rw [abs_lt] at hbad hn_near
  linarith

/-- Characterization of super-exponential threshold sequences (`Theorem 2`): for any strictly
increasing positive sequence `x : ℕ → ℕ` with `2 * x n ≤ x (n + 1)` eventually, there exist
disjoint difference sets `A, B ⊆ ℕ` with `A(x n) * B(x n) / x n → 2` if and only if
`x (n + 1) / x n → ∞`. -/
theorem theorem2_iff {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (h2x : ∀ᶠ n in Filter.atTop, 2 * x n ≤ x (n + 1)) :
    (∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧
      Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
        Filter.atTop (nhds 2)) ↔
      Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop Filter.atTop := by
  refine ⟨?_, ?_⟩
  · rintro ⟨A, B, hAB, hlim⟩
    exact theorem2_i hAB hx_mono hx_pos h2x hlim
  · intro hratio
    exact theorem2_ii_basic hx_mono hx_pos hratio

/-- Combined `Theorem 1` statement: if `A, B ⊆ ℕ` have disjoint difference sets and
`A(x n) * B(x n) / x n → 2` along a strictly increasing positive sequence `x : ℕ → ℕ`, then
`Set.erdosFreudSP A B = 2`, parts `(i)` and `(ii)` hold uniformly on compact subintervals of
`(0, 1)` and `(1, 2)`, and `limsup (A(2 * x n) * B(2 * x n) / (2 * x n)) ≤ 3 / 2`. -/
theorem theorem1 {A B : Set ℕ} (hAB : A.AreDisjointDiffSets B)
    {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hlim : Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2)) :
    Set.erdosFreudSP A B = 2 ∧
      (∀ ⦃c₁ c₂ : ℝ⦄, 0 < c₁ → c₁ < c₂ → c₂ < 1 → ∀ ε > 0,
        ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₁ * (x n : ℝ) ≤ y → y ≤ c₂ * (x n : ℝ) →
          |(A.realCount y * B.realCount y : ℝ) / y - 1| < ε) ∧
      (∀ ⦃c₃ c₄ : ℝ⦄, 1 < c₃ → c₃ < c₄ → c₄ < 2 → ∀ ε > 0,
        ∀ᶠ n in Filter.atTop, ∀ y : ℝ, c₃ * (x n : ℝ) ≤ y → y ≤ c₄ * (x n : ℝ) →
          |(A.realCount y * B.realCount y : ℝ) / (x n : ℝ) - 2| < ε) ∧
      Filter.limsup
        (fun n ↦ (A.realCount (2 * x n : ℝ) * B.realCount (2 * x n : ℝ) : ℝ) / (2 * (x n : ℝ)))
        Filter.atTop ≤ 3 / 2 :=
  ⟨hAB.erdosFreudSP_eq_two_of_tendsto
      (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop) hlim,
    theorem1_i hAB hx_mono hx_pos hlim,
    theorem1_ii hAB hx_mono hx_pos hlim,
    theorem1_iii_limsup_le hAB hx_mono hx_pos hlim⟩

/-- Joint intended-domain non-vacuity witness: taking `x n = Nat.factorial (n + 3)` gives an
explicit strictly increasing positive sequence with `2 * x n ≤ x (n + 1)` and infinite disjoint
difference sets `A, B ⊆ ℕ` satisfying `A(x n) * B(x n) / x n → 2`, jointly inhabiting all
hypotheses of `theorem1` and `theorem2_i`. -/
theorem nonvacuity_extremal_pair :
    ∃ (A B : Set ℕ) (x : ℕ → ℕ),
      A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      StrictMono x ∧ (∀ n, 0 < x n) ∧ (∀ᶠ n in Filter.atTop, 2 * x n ≤ x (n + 1)) ∧
      Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
        Filter.atTop (nhds 2) := by
  let x : ℕ → ℕ := fun n ↦ Nat.factorial (n + 3)
  have hx_pos : ∀ n, 0 < x n := fun n ↦ Nat.factorial_pos (n + 3)
  have hx_succ : ∀ n, x (n + 1) = (n + 4) * x n := fun n ↦ by
    dsimp only [x]
    rw [show n + 1 + 3 = (n + 3) + 1 by omega, Nat.factorial_succ]
  have hx_mono : StrictMono x := strictMono_nat_of_lt_succ fun n ↦ by
    rw [hx_succ n]
    have hp := hx_pos n
    nlinarith
  have h2x : ∀ᶠ n in Filter.atTop, 2 * x n ≤ x (n + 1) := Filter.Eventually.of_forall fun n ↦ by
    rw [hx_succ n]
    exact Nat.mul_le_mul_right _ (by omega)
  have hratio : Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ))
      Filter.atTop Filter.atTop := by
    have hcongr : (fun n : ℕ ↦ (x (n + 1) : ℝ) / (x n : ℝ)) = fun n : ℕ ↦ (n : ℝ) + 4 := by
      ext n
      have hxn_ne : (x n : ℝ) ≠ 0 := by exact_mod_cast (hx_pos n).ne'
      have hcast : (x (n + 1) : ℝ) = ((n : ℝ) + 4) * (x n : ℝ) := by
        exact_mod_cast hx_succ n
      rw [hcast, mul_div_cancel_right₀ _ hxn_ne]
    rw [hcongr]
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨A, B, hAB, hA_inf, hB_inf, hlim⟩ := theorem2_ii hx_mono hx_pos hratio
  exact ⟨A, B, x, hAB, hA_inf, hB_inf, hx_mono, hx_pos, h2x, hlim⟩

end Theorem2

end Papers.arxiv_2208_11357
