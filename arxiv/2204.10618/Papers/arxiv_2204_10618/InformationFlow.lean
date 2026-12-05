module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Papers.arxiv_2204_10618.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Papers.arxiv_2204_10618.SpectralAndNorms

/-!
# Information-Flow Bounds for Memory Vectors and Dependence Factors

Formalizes the children-to-parent information-flow inequalities on trees: the repaired polynomial
inequality (`prop:poly_inequality`), mixing bounds on the subpattern dependence factor
(`prop:mixing_dependence`), Hadamard-product memory-vector contraction (`prop:hadamard`), and
root-by-children memory-vector contraction (`prop:rootByChildren`), together with sharp direct
single-level linear bounds via Bernoulli–Weierstrass and exponential convexity (used for the
unsolvability thresholds). Counterexamples to the original `4 * ε / (1 + 2 * ε)` and unconditional
strict-inequality statements reside in `InformationFlowCounterexamples.lean`.

## Main declarations

* `one_add_div_pow_le`, `one_add_div_pow_lt`: repaired polynomial upper bounds
  `(1 + S / d) ^ d ≤ 1 + (1 + ε) * S` (and `<` for `2 ≤ d`, `0 < S`) under `S ≤ 2 * ε / (1 + ε)`.
* `abs_dependenceFactor_sub_one_le`, `abs_dependenceFactor_sub_one_le_two_mul_sq`,
  `abs_dependenceFactor_sub_one_lt`: repaired subpattern dependence-factor mixing bounds.
* `dependenceFactor_mul_weightedL2Norm_le`, `dependenceFactor_mul_weightedL2Norm_lt`,
  `dependenceFactor_pos_of_sum_norm_le`, `weightedL2Norm_hadamard_le`,
  `weightedL2Norm_hadamard_lt`: repaired Hadamard-product memory-vector bounds.
* `dependenceFactor_mul_weightedL2Norm_rootByChildren_le`,
  `dependenceFactor_mul_weightedL2Norm_rootByChildren_lt`,
  `weightedL2Norm_rootByChildren_le`, `weightedL2Norm_rootByChildren_lt`: repaired
  root-by-children contraction bounds.
* `three_quarters_add_sum_le_prod_one_add`, `three_quarters_le_prod_one_add`,
  `three_quarters_le_dependenceFactor_of_sum_le`, `weightedL2Norm_rootByChildren_direct_le`,
  `dependenceFactor_mul_weightedL2Norm_rootByChildren_eight_fifths_le`: sharp direct single-level
  bounds at `S_node ≤ 1` and `S_node ≤ 8 / 5`.

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`):
  * Section 6 (`sec:try_again`):
    * Lemma 6.1: `one_add_div_pow_le`, `one_add_div_pow_lt`.
    * Lemma 6.2: `abs_dependenceFactor_sub_one_le`,
      `abs_dependenceFactor_sub_one_le_two_mul_sq`, `abs_dependenceFactor_sub_one_lt`.
    * Theorem 6.3: `dependenceFactor_mul_weightedL2Norm_le`,
      `dependenceFactor_mul_weightedL2Norm_lt`, `dependenceFactor_pos_of_sum_norm_le`,
      `weightedL2Norm_hadamard_le`, `weightedL2Norm_hadamard_lt`.
    * Theorem 6.4:
      `dependenceFactor_mul_weightedL2Norm_rootByChildren_le`,
      `dependenceFactor_mul_weightedL2Norm_rootByChildren_lt`,
      `weightedL2Norm_rootByChildren_le`, `weightedL2Norm_rootByChildren_lt`.

## Formalization notes

* In Lemma 6.1 and downstream Lemma 6.2, Theorem 6.3, and
  Theorem 6.4, bounding `1 / c!` by `1 / 2 ^ c` instead of `1 / 2 ^ (c - 1)` at `c = 2` wrote
  `4 * ε / (1 + 2 * ε)` in place of `2 * ε / (1 + ε)` (and `4 * ε ^ 2 / (1 + 2 * ε)` with
  positivity threshold `ε < (1 + √5) / 4` in place of `2 * ε ^ 2 / (1 + ε)` with positivity
  threshold `ε < 1`); refuted in `InformationFlowCounterexamples.lean` by
  `not_poly_inequality_four_div`, `not_mixing_dependence_four_div`, and
  `not_hadamard_and_rootByChildren_four_div`.
* Strict inequalities `<` in Lemma 6.2, Theorem 6.3, and Theorem 6.4 require `1 ≤ d` and a
  nontrivial child memory vector (`∃ c, m c ≠ 0`, or `∀ c, 0 < C c` with
  `∃ c, normLikelihood π (α c) ≠ 1`), since both sides vanish when `d = 0` or all `m c = 0`
  (`not_strict_at_uniform_likelihood` in `InformationFlowCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix
open Finset ProbabilityTheory

/-! ### 1. Local Weighted-Norm and Elementary Product Helpers -/

section NormHelpers

variable {S : Type*} [Fintype S]

private lemma weightedL2Norm_mono_abs {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) {x y : S → ℝ}
    (hxy : ∀ i, |x i| ≤ y i) : weightedL2Norm π x ≤ weightedL2Norm π y := by
  rw [weightedL2Norm_def, weightedL2Norm_def]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ i))
  rw [← sq_abs (x i)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2

private lemma weightedL2Norm_strictMono_abs {π : S → ℝ} (hπ : ∀ i, 0 < π i) {x y : S → ℝ}
    (hxy : ∀ i, |x i| ≤ y i) (hlt : ∃ i, |x i| < y i) :
    weightedL2Norm π x < weightedL2Norm π y := by
  obtain ⟨i₀, hi₀⟩ := hlt
  have hnonneg_x : 0 ≤ ∑ i : S, π i * (x i) ^ 2 :=
    sum_nonneg fun i _ ↦ mul_nonneg (hπ i).le (sq_nonneg _)
  rw [weightedL2Norm_def, weightedL2Norm_def]
  refine Real.sqrt_lt_sqrt hnonneg_x (sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, ?_⟩)
  · refine mul_le_mul_of_nonneg_left ?_ (hπ i).le
    rw [← sq_abs (x i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hxy i) 2
  · refine mul_lt_mul_of_pos_left ?_ (hπ i₀)
    rw [← sq_abs (x i₀)]
    exact pow_lt_pow_left₀ hi₀ (abs_nonneg _) two_ne_zero

private lemma inf'_lt_one_of_isProbDist [Nontrivial S] {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) : univ.inf' univ_nonempty π < 1 := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne S
  have hsum : π i + π j ≤ 1 := by
    classical
    calc π i + π j = ∑ x ∈ ({i, j} : Finset S), π x := (sum_pair hij).symm
      _ ≤ ∑ x : S, π x := sum_le_univ_sum_of_nonneg hπ.nonneg
      _ = 1 := hπ.sum_eq_one
  linarith [inf'_le π (mem_univ i), hπ_pos j]

private lemma abs_prod_one_add_sub_one_le {d : ℕ} (x : Fin d → ℝ) :
    |(∏ c : Fin d, (1 + x c)) - 1| ≤ (∏ c : Fin d, (1 + |x c|)) - 1 := by
  rw [prod_one_add_eq_one_add_sum_powerset x, prod_one_add_eq_one_add_sum_powerset (fun c ↦ |x c|),
    add_sub_cancel_left, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun C _ ↦ ?_)
  rw [Finset.abs_prod]

private lemma prod_le_prod_nonneg {ι : Type*} (A : Finset ι) {f g : ι → ℝ}
    (hf : ∀ c ∈ A, 0 ≤ f c) (hfg : ∀ c ∈ A, f c ≤ g c) :
    ∏ c ∈ A, f c ≤ ∏ c ∈ A, g c := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a B))
      (ih (fun c hc ↦ hf c (mem_insert_of_mem hc)) fun c hc ↦ hfg c (mem_insert_of_mem hc))
      (prod_nonneg fun c hc ↦ hf c (mem_insert_of_mem hc))
      ((hf a (mem_insert_self a B)).trans (hfg a (mem_insert_self a B)))

private lemma prod_one_add_le_exp_sum {d : ℕ} {a : Fin d → ℝ} (ha : ∀ c, 0 ≤ a c) :
    ∏ c : Fin d, (1 + a c) ≤ Real.exp (∑ c : Fin d, a c) := by
  rw [Real.exp_sum]
  exact prod_le_prod_nonneg univ (fun c _ ↦ by linarith [ha c]) fun c _ ↦ by
    linarith [Real.add_one_le_exp (a c)]

private lemma prod_one_add_le_one_add_div_pow {d : ℕ} {a : Fin d → ℝ} (ha : ∀ c, 0 ≤ a c) :
    ∏ c : Fin d, (1 + a c) ≤ (1 + (∑ c : Fin d, a c) / d) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · set μ : ℝ := 1 + (∑ c : Fin d, a c) / d
    have hμ : 0 < μ := by
      have hsum : 0 ≤ ∑ c : Fin d, a c := sum_nonneg fun c _ ↦ ha c
      positivity
    have hstep : ∏ c : Fin d, ((1 + a c) / μ) ≤ 1 := by
      calc ∏ c : Fin d, ((1 + a c) / μ)
          = ∏ c : Fin d, (1 + ((1 + a c) / μ - 1)) := by simp
        _ ≤ ∏ c : Fin d, Real.exp ((1 + a c) / μ - 1) :=
            prod_le_prod_nonneg univ
              (fun c _ ↦ by linarith [div_nonneg (by linarith [ha c] : 0 ≤ 1 + a c) hμ.le])
              fun c _ ↦ by linarith [Real.add_one_le_exp ((1 + a c) / μ - 1)]
        _ = Real.exp (∑ c : Fin d, ((1 + a c) / μ - 1)) := (Real.exp_sum _ _).symm
        _ = 1 := by
            have hzero : ∑ c : Fin d, ((1 + a c) / μ - 1) = 0 := by
              have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
              simp only [sum_sub_distrib, ← sum_div, sum_add_distrib, sum_const, card_univ,
                Fintype.card_fin, nsmul_eq_mul, mul_one]
              rw [sub_eq_zero, div_eq_iff hμ.ne']
              simp only [μ]
              field_simp [hd_ne]
            rw [hzero, Real.exp_zero]
    rw [prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_fin,
      div_le_one (pow_pos hμ d)] at hstep
    exact hstep

end NormHelpers

/-! ### 2. Repaired Polynomial Inequality -/

section PolyInequality

private lemma two_pow_pred_le_factorial : ∀ c : ℕ, 1 ≤ c → 2 ^ (c - 1) ≤ c.factorial
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ', Nat.factorial_succ]
    exact Nat.mul_le_mul (by omega) ih

private lemma choose_mul_div_pow_le {d c : ℕ} (hc : 2 ≤ c) (hcd : c ≤ d) {S : ℝ} (hS : 0 ≤ S) :
    (d.choose c : ℝ) * (S / d) ^ c ≤ S ^ c / (2 : ℝ) ^ (c - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcfac : (0 : ℝ) < c.factorial := Nat.cast_pos.mpr (Nat.factorial_pos c)
  have hchoose : (d.choose c : ℝ) * c.factorial ≤ (d : ℝ) ^ c := by
    exact_mod_cast (show d.choose c * c.factorial ≤ d ^ c from by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow d c)
  have h1 : (d.choose c : ℝ) / (d : ℝ) ^ c ≤ 1 / (c.factorial : ℝ) := by
    rw [div_le_div_iff₀ (pow_pos hd_pos c) hcfac, one_mul]
    exact hchoose
  have h2 : (1 : ℝ) / (c.factorial : ℝ) ≤ 1 / (2 : ℝ) ^ (c - 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast two_pow_pred_le_factorial c (by omega)
  calc (d.choose c : ℝ) * (S / d) ^ c
      = S ^ c * ((d.choose c : ℝ) / (d : ℝ) ^ c) := by rw [div_pow]; ring
    _ ≤ S ^ c * (1 / (2 : ℝ) ^ (c - 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hS c)
    _ = S ^ c / (2 : ℝ) ^ (c - 1) := by ring

private lemma choose_two_mul_div_sq_lt {d : ℕ} (hd : 2 ≤ d) {S : ℝ} (hS : 0 < S) :
    (d.choose 2 : ℝ) * (S / d) ^ 2 < S ^ 2 / (2 : ℝ) ^ (2 - 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hchoose : (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self d).two_dvd (by norm_num)]
    push_cast
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hchoose, div_pow, show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  have hlt : ((d : ℝ) * ((d : ℝ) - 1) / 2) / (d : ℝ) ^ 2 < 1 / 2 := by
    rw [div_lt_div_iff₀ (pow_pos hd_pos 2) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  calc ((d : ℝ) * ((d : ℝ) - 1) / 2) * (S ^ 2 / (d : ℝ) ^ 2)
      = S ^ 2 * (((d : ℝ) * ((d : ℝ) - 1) / 2) / (d : ℝ) ^ 2) := by ring
    _ < S ^ 2 * (1 / 2) := mul_lt_mul_of_pos_left hlt (pow_pos hS 2)
    _ = S ^ 2 / 2 := by ring

private lemma sum_Icc_two_pow_div_le {d : ℕ} {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε)
    (hSε : S ≤ 2 * ε / (1 + ε)) :
    ∑ c ∈ Icc 2 d, S ^ c / (2 : ℝ) ^ (c - 1) ≤ ε * S := by
  have h1ε : 0 < 1 + ε := by linarith
  have hS_lt_two : S < 2 := by
    have : 2 * ε / (1 + ε) < 2 := by
      rw [div_lt_iff₀ h1ε]; linarith
    linarith
  have h2S : 0 < 2 - S := by linarith
  by_cases hd : d < 2
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity
  · push Not at hd
    have hbij : ∑ c ∈ Icc 2 d, S ^ c / (2 : ℝ) ^ (c - 1) =
        (S ^ 2 / 2) * ∑ j ∈ range (d - 1), (S / 2) ^ j := by
      rw [mul_sum]
      refine sum_nbij' (fun c ↦ c - 2) (fun j ↦ j + 2)
        (fun c hc ↦ mem_range.mpr (by rw [mem_Icc] at hc; omega))
        (fun j hj ↦ mem_Icc.mpr (by rw [mem_range] at hj; omega))
        (fun c hc ↦ by rw [mem_Icc] at hc; omega)
        (fun j _ ↦ by omega) fun c hc ↦ ?_
      rw [mem_Icc] at hc
      obtain ⟨k, rfl⟩ : ∃ k, c = k + 2 := ⟨c - 2, by omega⟩
      simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega, pow_add, div_pow]
      ring
    have hgeom : ∑ j ∈ range (d - 1), (S / 2) ^ j ≤ 2 / (2 - S) := by
      have hne : S / 2 ≠ 1 := by linarith
      have hne' : S / 2 - 1 ≠ 0 := sub_ne_zero.mpr hne
      rw [geom_sum_eq hne]
      have hnonneg : 0 ≤ (S / 2) ^ (d - 1) := pow_nonneg (by linarith) _
      have hrew : ((S / 2) ^ (d - 1) - 1) / (S / 2 - 1) =
          (2 - 2 * (S / 2) ^ (d - 1)) / (2 - S) := by
        rw [div_eq_div_iff hne' h2S.ne']
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) h2S.le
    calc ∑ c ∈ Icc 2 d, S ^ c / (2 : ℝ) ^ (c - 1)
        = (S ^ 2 / 2) * ∑ j ∈ range (d - 1), (S / 2) ^ j := hbij
      _ ≤ (S ^ 2 / 2) * (2 / (2 - S)) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = S ^ 2 / (2 - S) := by field_simp [h2S.ne']
      _ ≤ ε * S := by
          rw [div_le_iff₀ h2S]
          have hmul : S * (1 + ε) ≤ 2 * ε := (le_div_iff₀ h1ε).mp hSε
          nlinarith

private lemma binom_tail_eq {d : ℕ} (hd : 2 ≤ d) (S : ℝ) :
    (1 + S / d) ^ d = 1 + S + ∑ c ∈ Icc 2 d, (d.choose c : ℝ) * (S / d) ^ c := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [add_comm 1 (S / d), add_pow]
  have hrange : range (d + 1) = insert 0 (insert 1 (Icc 2 d)) := by
    ext c
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hrange, sum_insert (by simp), sum_insert (by simp)]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_pow, pow_one,
    Nat.choose_one_right, div_mul_cancel₀ _ hd_ne]
  have hcomm : ∑ c ∈ Icc 2 d, (S / d) ^ c * (d.choose c : ℝ) =
      ∑ c ∈ Icc 2 d, (d.choose c : ℝ) * (S / d) ^ c :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm, add_assoc]

/-- Nonstrict polynomial upper bound `(1 + S / d) ^ d ≤ 1 + (1 + ε) * S` valid for every
degree `d : ℕ` and `0 ≤ S ≤ 2 * ε / (1 + ε)` (`0 < ε`). -/
theorem one_add_div_pow_le (d : ℕ) {S ε : ℝ} (hS : 0 ≤ S) (hε : 0 < ε)
    (hSε : S ≤ 2 * ε / (1 + ε)) :
    (1 + S / d) ^ d ≤ 1 + (1 + ε) * S := by
  rcases lt_or_ge d 2 with hd | hd
  · interval_cases d
    · simp; nlinarith
    · simp; nlinarith
  · rw [binom_tail_eq hd S, show 1 + (1 + ε) * S = 1 + S + ε * S by ring]
    refine add_le_add le_rfl ?_
    exact (sum_le_sum fun c hc ↦ choose_mul_div_pow_le (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hS).trans
      (sum_Icc_two_pow_div_le hS hε hSε)

/-- Strict polynomial upper bound `(1 + S / d) ^ d < 1 + (1 + ε) * S` for `2 ≤ d`, `0 < S`,
`0 < ε`, and `S ≤ 2 * ε / (1 + ε)`. -/
theorem one_add_div_pow_lt {d : ℕ} (hd : 2 ≤ d) {S ε : ℝ} (hS : 0 < S) (hε : 0 < ε)
    (hSε : S ≤ 2 * ε / (1 + ε)) :
    (1 + S / d) ^ d < 1 + (1 + ε) * S := by
  rw [binom_tail_eq hd S, show 1 + (1 + ε) * S = 1 + S + ε * S by ring]
  refine add_lt_add_of_le_of_lt le_rfl ?_
  have hlt : ∑ c ∈ Icc 2 d, (d.choose c : ℝ) * (S / d) ^ c <
      ∑ c ∈ Icc 2 d, S ^ c / (2 : ℝ) ^ (c - 1) :=
    sum_lt_sum (fun c hc ↦ choose_mul_div_pow_le (mem_Icc.mp hc).1 (mem_Icc.mp hc).2 hS.le)
      ⟨2, mem_Icc.mpr ⟨le_rfl, hd⟩, choose_two_mul_div_sq_lt hd hS⟩
  exact hlt.trans_le (sum_Icc_two_pow_div_le hS.le hε hSε)

end PolyInequality

/-! ### 3. Repaired Mixing Bounds on the Dependence Factor -/

section MixingDependence

variable {S : Type*} [Fintype S]

private lemma sum_filter_card_ge_two_abs_le {d : ℕ} (x : Fin d → ℝ) :
    ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card), ∏ c ∈ C, |x c| ≤
      (1 + (∑ c : Fin d, |x c|) / d) ^ d - 1 - ∑ c : Fin d, |x c| := by
  have hexp := prod_one_add_eq_one_add_sum_powerset (fun c : Fin d ↦ |x c|)
  have hsplit : (univ : Finset (Fin d)).powerset.erase ∅ =
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1)) ∪
        ((univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card)) := by
    ext C
    simp only [mem_erase, mem_powerset, subset_univ, and_true, mem_union, mem_filter, true_and]
    exact ⟨fun hne ↦ by have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega,
      by rintro (h1 | h2) <;> exact (Finset.card_pos.mp (by omega)).ne_empty⟩
  have hdisj : Disjoint
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1))
      ((univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hcard1 : ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1),
      ∏ c ∈ C, |x c| = ∑ c : Fin d, |x c| := by
    have heq : (univ : Finset (Fin d)).powerset.filter (fun C ↦ C.card = 1) =
        (univ : Finset (Fin d)).image (fun c ↦ ({c} : Finset (Fin d))) := by
      ext C
      simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_image, mem_univ,
        Finset.card_eq_one]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    rw [heq, sum_image fun _ _ _ _ h ↦ Finset.singleton_injective h]
    exact sum_congr rfl fun c _ ↦ prod_singleton _ _
  rw [hsplit, sum_union hdisj, hcard1] at hexp
  linarith [prod_one_add_le_one_add_div_pow (fun c : Fin d ↦ abs_nonneg (x c))]

private lemma abs_dependenceFactor_sub_one_le_sum_pi {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (P : Fin d → Matrix S S ℝ) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    (α : Fin d → S → ℝ) (hα : ∀ c, 0 < α c ⬝ᵥ π) :
    |dependenceFactor π P α - 1| ≤
      ∑ i : S, π i * ((1 + (∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) / d) ^ d -
        1 - ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) := by
  rw [dependenceFactor_eq_expansion hπ P hstat α hα, add_sub_cancel_left, sum_comm]
  simp_rw [← mul_sum]
  calc |∑ i : S, π i * ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card),
          ∏ c ∈ C, (P c *ᵥ normLikelihood π (α c) - 1) i|
      ≤ ∑ i : S, |π i * ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card),
          ∏ c ∈ C, (P c *ᵥ normLikelihood π (α c) - 1) i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, π i * ∑ C ∈ (univ : Finset (Fin d)).powerset.filter (fun C ↦ 2 ≤ C.card),
          ∏ c ∈ C, |(P c *ᵥ normLikelihood π (α c) - 1) i| := by
        refine sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hπ.nonneg i)]
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (hπ.nonneg i)
        exact sum_le_sum fun C _ ↦ by rw [Finset.abs_prod]
    _ ≤ ∑ i : S, π i * ((1 + (∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) / d) ^ d -
          1 - ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (sum_filter_card_ge_two_abs_le _) (hπ.nonneg i)

/-- Nonstrict mixing bound on the dependence factor: under
`∑ c, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)`, the deviation `|D(∂) - 1|` is at
most `ε * ∑ c, ‖P c *ᵥ normLikelihood π (α c) - 1‖`. -/
theorem abs_dependenceFactor_sub_one_le {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (P : Fin d → Matrix S S ℝ) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    (α : Fin d → S → ℝ) (hα : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) :
    |dependenceFactor π P α - 1| ≤
      ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ := by
  refine (abs_dependenceFactor_sub_one_le_sum_pi hπ P hstat α hα).trans ?_
  calc ∑ i : S, π i * ((1 + (∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) / d) ^ d -
          1 - ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|)
      ≤ ∑ i : S, π i * (ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖) := by
        refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg i)
        set Si : ℝ := ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|
        have hSi_le : Si ≤ ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ :=
          sum_le_sum fun c _ ↦ by
            rw [← Real.norm_eq_abs]
            exact norm_le_pi_norm (P c *ᵥ normLikelihood π (α c) - 1) i
        have hpoly := one_add_div_pow_le d (sum_nonneg fun c _ ↦ abs_nonneg _) hε
          (hSi_le.trans hsum)
        nlinarith
    _ = ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ := by
        rw [← sum_mul, hπ.sum_eq_one, one_mul]

/-- Quadratic corollary of the dependence-factor mixing bound:
`|D(∂) - 1| ≤ 2 * ε ^ 2 / (1 + ε)` under the `2 * ε / (1 + ε)` uniform-norm sum condition. -/
theorem abs_dependenceFactor_sub_one_le_two_mul_sq {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (P : Fin d → Matrix S S ℝ) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    (α : Fin d → S → ℝ) (hα : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) :
    |dependenceFactor π P α - 1| ≤ 2 * ε ^ 2 / (1 + ε) :=
  (abs_dependenceFactor_sub_one_le hπ P hstat α hα hε hsum).trans
    ((mul_le_mul_of_nonneg_left hsum hε.le).trans_eq (by ring))

/-- Strict mixing bound on the dependence factor when `∀ i, 0 < π i` and at least one
pushed-forward memory vector `P c *ᵥ normLikelihood π (α c) - 1` is nonzero. -/
theorem abs_dependenceFactor_sub_one_lt {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) (P : Fin d → Matrix S S ℝ)
    (hstat : ∀ c, IsStationaryMeasure (P c) π) (α : Fin d → S → ℝ) (hα : ∀ c, 0 < α c ⬝ᵥ π)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε))
    (hne : ∃ c, P c *ᵥ normLikelihood π (α c) - 1 ≠ 0) :
    |dependenceFactor π P α - 1| <
      ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hS_pos : 0 < ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hc₀)
      (single_le_sum (f := fun c : Fin d ↦ ‖P c *ᵥ normLikelihood π (α c) - 1‖)
        (fun c _ ↦ norm_nonneg _) (mem_univ c₀))
  rcases (Nat.succ_le_of_lt (Fin.pos c₀)).eq_or_lt with hd1 | hd2
  · obtain rfl : d = 1 := hd1.symm
    have hD1 : dependenceFactor π P α = 1 := by
      have hdot : (P 0 *ᵥ normLikelihood π (α 0)) ⬝ᵥ π = 1 := by
        rw [mulVec_dotProduct_stationary (hstat 0)]
        simp only [normLikelihood_apply, dotProduct]
        calc ∑ i : S, (α 0 ⬝ᵥ π)⁻¹ * α 0 i * π i
            = (α 0 ⬝ᵥ π)⁻¹ * ∑ i : S, α 0 i * π i := by
              rw [mul_sum]; refine sum_congr rfl fun i _ ↦ by ring
          _ = (α 0 ⬝ᵥ π)⁻¹ * (α 0 ⬝ᵥ π) := rfl
          _ = 1 := inv_mul_cancel₀ (hα 0).ne'
      rw [dependenceFactor_apply]
      calc ∑ i : S, π i * ∏ c : Fin 1, (P c *ᵥ normLikelihood π (α c)) i
          = ∑ i : S, π i * (P 0 *ᵥ normLikelihood π (α 0)) i :=
            sum_congr rfl fun i _ ↦ by rw [Fin.prod_univ_one]
        _ = (P 0 *ᵥ normLikelihood π (α 0)) ⬝ᵥ π :=
            sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = 1 := hdot
    rw [hD1, sub_self, abs_zero]
    exact mul_pos hε hS_pos
  · have _ : Nonempty S := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hc₀ (Subsingleton.elim _ _)
    refine (abs_dependenceFactor_sub_one_le_sum_pi hπ P hstat α hα).trans_lt ?_
    calc ∑ i : S, π i * ((1 + (∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|) / d) ^ d -
            1 - ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|)
        < ∑ i : S, π i * (ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖) := by
          refine sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦ mul_lt_mul_of_pos_left ?_ (hπ_pos i)
          set Si : ℝ := ∑ c : Fin d, |(P c *ᵥ normLikelihood π (α c) - 1) i|
          have hSi_nonneg : 0 ≤ Si := sum_nonneg fun c _ ↦ abs_nonneg _
          have hSi_le : Si ≤ ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ :=
            sum_le_sum fun c _ ↦ by
              rw [← Real.norm_eq_abs]
              exact norm_le_pi_norm (P c *ᵥ normLikelihood π (α c) - 1) i
          rcases eq_or_lt_of_le hSi_nonneg with h0 | hpos
          · rw [← h0]; simp only [zero_div, add_zero, one_pow, sub_self]
            exact mul_pos hε hS_pos
          · have hpoly := one_add_div_pow_lt (Nat.succ_le_of_lt hd2) hpos hε (hSi_le.trans hsum)
            have hmul : ε * Si ≤ ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ :=
              mul_le_mul_of_nonneg_left hSi_le hε.le
            linarith
      _ = ε * ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ := by
          rw [← sum_mul, hπ.sum_eq_one, one_mul]

end MixingDependence

/-! ### 4. Repaired Hadamard-Product and Root-by-Children Contraction Bounds -/

section HadamardAndRootByChildren

variable {S : Type*} [Fintype S]

private lemma weightedL2Norm_pos_of_ne {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i) {x : S → ℝ}
    (hx : x ≠ 0) : 0 < weightedL2Norm π x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  rw [weightedL2Norm_def, Real.sqrt_pos]
  exact lt_of_lt_of_le (mul_pos (hπ_pos i₀) (sq_pos_of_ne_zero hi₀))
    (single_le_sum (f := fun i : S ↦ π i * (x i) ^ 2)
      (fun i _ ↦ mul_nonneg (hπ_pos i).le (sq_nonneg _)) (mem_univ i₀))

private lemma dependenceFactor_mul_weightedL2Norm_le_prod_sub_one {d : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) {P : Fin d → Matrix S S ℝ} (hP : ∀ c, IsStochasticMatrix (P c))
    {α : Fin d → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π) :
    let ρ : S → ℝ := fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i
    dependenceFactor π P α * weightedL2Norm π (normLikelihood π ρ - 1) ≤
      weightedL2Norm π
        (fun i ↦ (∏ c : Fin d, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i)) - 1) := by
  intro ρ
  set D : ℝ := dependenceFactor π P α
  set X : S → ℝ := fun i ↦ (∏ c : Fin d, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i)) - 1
  have hD_nn : 0 ≤ D :=
    dependenceFactor_nonneg hπ.nonneg (fun c x y ↦ (hP c).nonneg x y) hα_nn
      fun c ↦ (hα_pos c).le
  rcases eq_or_lt_of_le hD_nn with hD0 | hD_pos
  · rw [← hD0, zero_mul]
    exact weightedL2Norm_nonneg π X
  · have hind_pos : 0 < indepProb π α := indepProb_pos hα_pos
    have hρ_dot : ρ ⬝ᵥ π = D * indepProb π α :=
      dotProduct_prod_mulVec_eq_dependenceFactor_mul_indepProb π P α hα_pos
    have hD_eq : D = 1 + l2Inner π X 1 := by
      rw [show D = dependenceFactor π P α from rfl, dependenceFactor_eq_sum_prod_one_add]
      have h1 : ∀ i : S, π i * ∏ c : Fin d, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i) =
          π i + π i * (X i * 1) := fun i ↦ by simp only [X]; ring
      simp_rw [h1, sum_add_distrib, hπ.sum_eq_one, l2Inner_def, Pi.one_apply]
    have hvec : D • (normLikelihood π ρ - 1) = X - (l2Inner π X 1) • (1 : S → ℝ) := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, mul_one,
        normLikelihood_apply, hρ_dot, mul_sub]
      have hdiv : D * ((D * indepProb π α)⁻¹ * ρ i) = (indepProb π α)⁻¹ * ρ i := by
        field_simp [hD_pos.ne', hind_pos.ne']
      have hexp : (indepProb π α)⁻¹ * ρ i = 1 + X i := by
        rw [show ρ i = ∏ c : Fin d, (P c *ᵥ α c) i from rfl,
          mulVec_prod_div_indepProb_eq_expansion π P α i]
        simp only [X, prod_one_add_eq_one_add_sum_powerset]
        ring
      rw [hdiv, hexp, hD_eq]
      ring
    rw [← abs_of_pos hD_pos, ← weightedL2Norm_smul, hvec]
    exact weightedL2Norm_sub_l2Inner_one_le hπ X

private lemma two_mul_sq_div_one_add_lt_one {ε : ℝ} (hε : 0 < ε) (hε_upper : ε < 1) :
    2 * ε ^ 2 / (1 + ε) < 1 := by
  rw [div_lt_one (by linarith)]
  nlinarith

/-- Nonstrict Hadamard-product memory-vector bound: under
`∑ c, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)`,
`D(∂) * ‖normLikelihood π ρ - 1‖_π ≤ (1 + ε) * ∑ c, ‖P c *ᵥ normLikelihood π (α c) - 1‖_π`. -/
theorem dependenceFactor_mul_weightedL2Norm_le {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    {P : Fin d → Matrix S S ℝ} (hP : ∀ c, IsStochasticMatrix (P c))
    {α : Fin d → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤
      (1 + ε) * ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) := by
  set m : Fin d → S → ℝ := fun c ↦ P c *ᵥ normLikelihood π (α c) - 1
  refine (dependenceFactor_mul_weightedL2Norm_le_prod_sub_one hπ hP hα_nn hα_pos).trans ?_
  have hpt : ∀ i : S, |(∏ c : Fin d, (1 + m c i)) - 1| ≤
      ((1 + ε) • ∑ c : Fin d, fun j : S ↦ |m c j|) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    set Si : ℝ := ∑ c : Fin d, |m c i|
    have hSi_le : Si ≤ ∑ c : Fin d, ‖m c‖ :=
      sum_le_sum fun c _ ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (m c) i
    have hpoly := one_add_div_pow_le d (sum_nonneg fun c _ ↦ abs_nonneg _) hε (hSi_le.trans hsum)
    exact (abs_prod_one_add_sub_one_le _).trans
      ((sub_le_sub_right (prod_one_add_le_one_add_div_pow fun c ↦ abs_nonneg _) 1).trans
        (by linarith))
  calc weightedL2Norm π (fun i ↦ (∏ c : Fin d, (1 + m c i)) - 1)
      ≤ weightedL2Norm π ((1 + ε) • ∑ c : Fin d, fun j : S ↦ |m c j|) :=
        weightedL2Norm_mono_abs hπ.nonneg hpt
    _ = (1 + ε) * weightedL2Norm π (∑ c : Fin d, fun j : S ↦ |m c j|) := by
        rw [weightedL2Norm_smul, abs_of_pos (by linarith)]
    _ ≤ (1 + ε) * ∑ c : Fin d, weightedL2Norm π (fun j : S ↦ |m c j|) :=
        mul_le_mul_of_nonneg_left (weightedL2Norm_sum_le hπ.nonneg _ _) (by linarith)
    _ = (1 + ε) * ∑ c : Fin d, weightedL2Norm π (m c) := by
        congr 1; refine sum_congr rfl fun c _ ↦ ?_
        simp only [weightedL2Norm_def, sq_abs]

/-- Strict Hadamard-product memory-vector bound when `∀ i, 0 < π i` and at least one
pushed-forward memory vector is nonzero. -/
theorem dependenceFactor_mul_weightedL2Norm_lt {d : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) {α : Fin d → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i)
    (hα_pos : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε))
    (hne : ∃ c, P c *ᵥ normLikelihood π (α c) - 1 ≠ 0) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      (1 + ε) * ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) := by
  set m : Fin d → S → ℝ := fun c ↦ P c *ᵥ normLikelihood π (α c) - 1
  obtain ⟨c₀, hc₀⟩ := hne
  rcases (Nat.succ_le_of_lt (Fin.pos c₀)).eq_or_lt with hd1 | hd2
  · obtain rfl : d = 1 := hd1.symm
    have hle := dependenceFactor_mul_weightedL2Norm_le_prod_sub_one hπ hP hα_nn hα_pos
    have hprod_eq :
        (fun i : S ↦ (∏ c : Fin 1, (1 + (P c *ᵥ normLikelihood π (α c) - 1) i)) - 1) = m 0 := by
      ext i
      rw [Fin.prod_univ_one]
      simp [m]
    rw [hprod_eq] at hle
    have hc₀0 : m 0 ≠ 0 := by rwa [Fin.eq_zero c₀] at hc₀
    have hpos : 0 < weightedL2Norm π (m 0) := weightedL2Norm_pos_of_ne hπ_pos hc₀0
    rw [Fin.sum_univ_one]
    exact hle.trans_lt (lt_mul_of_one_lt_left hpos (by linarith))
  · obtain ⟨i₀, hi₀⟩ : ∃ i, m c₀ i ≠ 0 := Function.ne_iff.mp hc₀
    refine (dependenceFactor_mul_weightedL2Norm_le_prod_sub_one hπ hP hα_nn hα_pos).trans_lt ?_
    have hpt : ∀ i : S, |(∏ c : Fin d, (1 + m c i)) - 1| ≤
        ((1 + ε) • ∑ c : Fin d, fun j : S ↦ |m c j|) i := fun i ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      set Si : ℝ := ∑ c : Fin d, |m c i|
      have hSi_le : Si ≤ ∑ c : Fin d, ‖m c‖ :=
        sum_le_sum fun c _ ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (m c) i
      have hpoly := one_add_div_pow_le d (sum_nonneg fun c _ ↦ abs_nonneg _) hε (hSi_le.trans hsum)
      exact (abs_prod_one_add_sub_one_le _).trans
        ((sub_le_sub_right (prod_one_add_le_one_add_div_pow fun c ↦ abs_nonneg _) 1).trans
          (by linarith))
    have hlt : ∃ i : S, |(∏ c : Fin d, (1 + m c i)) - 1| <
        ((1 + ε) • ∑ c : Fin d, fun j : S ↦ |m c j|) i := by
      refine ⟨i₀, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      set Si₀ : ℝ := ∑ c : Fin d, |m c i₀|
      have hSi₀_pos : 0 < Si₀ :=
        lt_of_lt_of_le (abs_pos.mpr hi₀)
          (single_le_sum (f := fun c : Fin d ↦ |m c i₀|) (fun c _ ↦ abs_nonneg _) (mem_univ c₀))
      have hSi₀_le : Si₀ ≤ ∑ c : Fin d, ‖m c‖ :=
        sum_le_sum fun c _ ↦ by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (m c) i₀
      have hpoly := one_add_div_pow_lt (Nat.succ_le_of_lt hd2) hSi₀_pos hε (hSi₀_le.trans hsum)
      exact (abs_prod_one_add_sub_one_le _).trans_lt
        ((sub_le_sub_right (prod_one_add_le_one_add_div_pow fun c ↦ abs_nonneg _) 1).trans_lt
          (by linarith))
    calc weightedL2Norm π (fun i ↦ (∏ c : Fin d, (1 + m c i)) - 1)
        < weightedL2Norm π ((1 + ε) • ∑ c : Fin d, fun j : S ↦ |m c j|) :=
          weightedL2Norm_strictMono_abs hπ_pos hpt hlt
      _ = (1 + ε) * weightedL2Norm π (∑ c : Fin d, fun j : S ↦ |m c j|) := by
          rw [weightedL2Norm_smul, abs_of_pos (by linarith)]
      _ ≤ (1 + ε) * ∑ c : Fin d, weightedL2Norm π (fun j : S ↦ |m c j|) :=
          mul_le_mul_of_nonneg_left (weightedL2Norm_sum_le hπ.nonneg _ _) (by linarith)
      _ = (1 + ε) * ∑ c : Fin d, weightedL2Norm π (m c) := by
          congr 1; refine sum_congr rfl fun c _ ↦ ?_
          simp only [weightedL2Norm_def, sq_abs]

/-- Positivity of `dependenceFactor π P α` (and lower bound `1 - 2 * ε ^ 2 / (1 + ε) ≤ D(∂)`)
whenever `0 < ε < 1` and `∑ c, ‖m c‖ ≤ 2 * ε / (1 + ε)`. -/
theorem dependenceFactor_pos_of_sum_norm_le {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    {P : Fin d → Matrix S S ℝ} (hstat : ∀ c, IsStationaryMeasure (P c) π)
    {α : Fin d → S → ℝ} (hα_pos : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hε_upper : ε < 1)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) :
    0 < dependenceFactor π P α := by
  have hbd := abs_dependenceFactor_sub_one_le_two_mul_sq hπ P hstat α hα_pos hε hsum
  have hlt := two_mul_sq_div_one_add_lt_one hε hε_upper
  linarith [(abs_le.mp hbd).1]

/-- Unconditional normalized Hadamard-product contraction when `0 < ε < 1`
(equivalently `2 * ε ^ 2 / (1 + ε) < 1`). -/
theorem weightedL2Norm_hadamard_le {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    {P : Fin d → Matrix S S ℝ} (hP : ∀ c, IsStochasticMatrix (P c))
    (hstat : ∀ c, IsStationaryMeasure (P c) π) {α : Fin d → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hε_upper : ε < 1)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε)) :
    weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤
      ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
        ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) := by
  have hden_pos : 0 < 1 - 2 * ε ^ 2 / (1 + ε) :=
    sub_pos.mpr (two_mul_sq_div_one_add_lt_one hε hε_upper)
  have hD_ge : 1 - 2 * ε ^ 2 / (1 + ε) ≤ dependenceFactor π P α := by
    linarith [(abs_le.mp
      (abs_dependenceFactor_sub_one_le_two_mul_sq hπ P hstat α hα_pos hε hsum)).1]
  have ha := dependenceFactor_mul_weightedL2Norm_le hπ hP hα_nn hα_pos hε hsum
  have hmul : (1 - 2 * ε ^ 2 / (1 + ε)) *
      weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤
      (1 + ε) * ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) :=
    (mul_le_mul_of_nonneg_right hD_ge (weightedL2Norm_nonneg _ _)).trans ha
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos, mul_comm]
  exact hmul

/-- Strict normalized Hadamard-product contraction when `0 < ε < 1`, `∀ i, 0 < π i`, and at
least one pushed-forward memory vector is nonzero. -/
theorem weightedL2Norm_hadamard_lt {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ} (hP : ∀ c, IsStochasticMatrix (P c))
    (hstat : ∀ c, IsStationaryMeasure (P c) π) {α : Fin d → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π) {ε : ℝ} (hε : 0 < ε)
    (hε_upper : ε < 1)
    (hsum : ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ 2 * ε / (1 + ε))
    (hne : ∃ c, P c *ᵥ normLikelihood π (α c) - 1 ≠ 0) :
    weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
        ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) := by
  have hden_pos : 0 < 1 - 2 * ε ^ 2 / (1 + ε) :=
    sub_pos.mpr (two_mul_sq_div_one_add_lt_one hε hε_upper)
  have hD_ge : 1 - 2 * ε ^ 2 / (1 + ε) ≤ dependenceFactor π P α := by
    linarith [(abs_le.mp
      (abs_dependenceFactor_sub_one_le_two_mul_sq hπ P hstat α hα_pos hε hsum)).1]
  have ha := dependenceFactor_mul_weightedL2Norm_lt hπ hπ_pos hP hα_nn hα_pos hε hsum hne
  have hmul : (1 - 2 * ε ^ 2 / (1 + ε)) *
      weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      (1 + ε) * ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) :=
    (mul_le_mul_of_nonneg_right hD_ge (weightedL2Norm_nonneg _ _)).trans_lt ha
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos, mul_comm]
  exact hmul

private lemma sum_norm_mulVec_sub_one_le [Nontrivial S] {d : ℕ} {π : S → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ} {α : Fin d → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin d → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {B : ℝ}
    (hC_sum : ∑ c : Fin d, C c ≤
      (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) * B) :
    (∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) ≤
        ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1)) ∧
      (∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖ ≤ B) := by
  set pmin : ℝ := univ.inf' univ_nonempty π
  have hpmin_pos : 0 < pmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hpmin_lt : pmin < 1 := inf'_lt_one_of_isProbDist hπ hπ_pos
  have h1pmin_pos : 0 < 1 - pmin := sub_pos.mpr hpmin_lt
  have hnorm_c : ∀ c : Fin d, IsNormalizedLikelihood π (normLikelihood π (α c)) :=
    fun c ↦ isNormalizedLikelihood_normLikelihood (hα_nn c) (hα_pos c)
  have hsum_l2 : ∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) ≤
      ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) :=
    sum_le_sum fun c _ ↦ hC_contract c _ (hnorm_c c)
  refine ⟨hsum_l2, ?_⟩
  have hsqrt_pmin : 0 < Real.sqrt pmin := Real.sqrt_pos.mpr hpmin_pos
  have hsqrt_1pmin : 0 < Real.sqrt (1 - pmin) := Real.sqrt_pos.mpr h1pmin_pos
  have hratio : Real.sqrt (pmin⁻¹ - 1) / Real.sqrt pmin = Real.sqrt (1 - pmin) / pmin := by
    have hinv : pmin⁻¹ - 1 = (1 - pmin) / pmin := by field_simp [hpmin_pos.ne']
    rw [hinv, Real.sqrt_div h1pmin_pos.le, div_div, Real.mul_self_sqrt hpmin_pos.le]
  calc ∑ c : Fin d, ‖P c *ᵥ normLikelihood π (α c) - 1‖
      ≤ ∑ c : Fin d,
          weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1) / Real.sqrt pmin :=
        sum_le_sum fun c _ ↦ norm_le_weightedL2Norm_div_sqrt_inf' hπ_pos _
    _ = (∑ c : Fin d, weightedL2Norm π (P c *ᵥ normLikelihood π (α c) - 1)) /
          Real.sqrt pmin := (sum_div _ _ _).symm
    _ ≤ (∑ c : Fin d, Real.sqrt (pmin⁻¹ - 1) * C c) / Real.sqrt pmin := by
        refine div_le_div_of_nonneg_right (hsum_l2.trans (sum_le_sum fun c _ ↦ ?_)) hsqrt_pmin.le
        rw [mul_comm (Real.sqrt _)]
        exact mul_le_mul_of_nonneg_left
          (weightedL2Norm_sub_one_le_sqrt_inv_inf'_sub_one hπ hπ_pos (hnorm_c c)) (hC_nn c)
    _ = (Real.sqrt (1 - pmin) / pmin) * ∑ c : Fin d, C c := by
        rw [← mul_sum, mul_div_right_comm, hratio]
    _ ≤ (Real.sqrt (1 - pmin) / pmin) * ((pmin / Real.sqrt (1 - pmin)) * B) :=
        mul_le_mul_of_nonneg_left hC_sum (by positivity)
    _ = B := by field_simp [hpmin_pos.ne', hsqrt_1pmin.ne']

/-- Nonstrict root-by-children memory-vector bound weighted by `D(∂)`. -/
theorem dependenceFactor_mul_weightedL2Norm_rootByChildren_le [Nontrivial S] {d : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) {α : Fin d → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin d → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε)
    (hC_sum : ∑ c : Fin d, C c ≤
      (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
        (2 * ε / (1 + ε))) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤
      (1 + ε) * ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  obtain ⟨hsum_l2, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos hC_nn hC_contract hC_sum
  exact (dependenceFactor_mul_weightedL2Norm_le hπ hP hα_nn hα_pos hε hsum_inf).trans
    (mul_le_mul_of_nonneg_left hsum_l2 (by linarith))

/-- Strict root-by-children memory-vector bound weighted by `D(∂)` when `∀ c, 0 < C c` and at
least one child normalized likelihood differs from `1`. -/
theorem dependenceFactor_mul_weightedL2Norm_rootByChildren_lt [Nontrivial S] {d : ℕ}
    {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) {α : Fin d → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin d → ℝ} (hC_pos : ∀ c, 0 < C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε)
    (hC_sum : ∑ c : Fin d, C c ≤
      (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
        (2 * ε / (1 + ε)))
    (hne : ∃ c, normLikelihood π (α c) ≠ 1) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      (1 + ε) * ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  obtain ⟨hsum_l2, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos (fun c ↦ (hC_pos c).le) hC_contract hC_sum
  by_cases hm : ∃ c, P c *ᵥ normLikelihood π (α c) - 1 ≠ 0
  · exact (dependenceFactor_mul_weightedL2Norm_lt hπ hπ_pos hP hα_nn hα_pos hε hsum_inf
      hm).trans_le (mul_le_mul_of_nonneg_left hsum_l2 (by linarith))
  · push Not at hm
    have hlhs : dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤ 0 := by
      refine (dependenceFactor_mul_weightedL2Norm_le hπ hP hα_nn hα_pos hε hsum_inf).trans ?_
      simp [hm]
    obtain ⟨c₀, hc₀⟩ := hne
    have hpos : 0 < C c₀ * weightedL2Norm π (normLikelihood π (α c₀) - 1) :=
      mul_pos (hC_pos c₀) (weightedL2Norm_pos_of_ne hπ_pos (sub_ne_zero.mpr hc₀))
    have hsum_pos : 0 < ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) :=
      lt_of_lt_of_le hpos (single_le_sum
        (f := fun c : Fin d ↦ C c * weightedL2Norm π (normLikelihood π (α c) - 1))
        (fun c _ ↦ mul_nonneg (hC_pos c).le (weightedL2Norm_nonneg _ _)) (mem_univ c₀))
    exact hlhs.trans_lt (mul_pos (by linarith) hsum_pos)

/-- Nonstrict unconditional root-by-children memory-vector contraction when `0 < ε < 1`
(equivalently `2 * ε ^ 2 / (1 + ε) < 1`). -/
theorem weightedL2Norm_rootByChildren_le [Nontrivial S] {d : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    {α : Fin d → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin d → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε) (hε_upper : ε < 1)
    (hC_sum : ∑ c : Fin d, C c ≤
      (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
        (2 * ε / (1 + ε))) :
    weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) ≤
      ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
        ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  obtain ⟨hsum_l2, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos hC_nn hC_contract hC_sum
  have hden_pos : 0 < 1 - 2 * ε ^ 2 / (1 + ε) :=
    sub_pos.mpr (two_mul_sq_div_one_add_lt_one hε hε_upper)
  exact (weightedL2Norm_hadamard_le hπ hP hstat hα_nn hα_pos hε hε_upper hsum_inf).trans
    (mul_le_mul_of_nonneg_left hsum_l2 (div_nonneg (by linarith) hden_pos.le))

/-- Strict unconditional root-by-children memory-vector contraction when `0 < ε < 1`,
`∀ c, 0 < C c`, and at least one child normalized likelihood differs from `1`. -/
theorem weightedL2Norm_rootByChildren_lt [Nontrivial S] {d : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin d → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    {α : Fin d → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin d → ℝ} (hC_pos : ∀ c, 0 < C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {ε : ℝ} (hε : 0 < ε) (hε_upper : ε < 1)
    (hC_sum : ∑ c : Fin d, C c ≤
      (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) *
        (2 * ε / (1 + ε)))
    (hne : ∃ c, normLikelihood π (α c) ≠ 1) :
    weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      ((1 + ε) / (1 - 2 * ε ^ 2 / (1 + ε))) *
        ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  have hden_pos : 0 < 1 - 2 * ε ^ 2 / (1 + ε) :=
    sub_pos.mpr (two_mul_sq_div_one_add_lt_one hε hε_upper)
  obtain ⟨_, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos (fun c ↦ (hC_pos c).le) hC_contract hC_sum
  have hD_ge : 1 - 2 * ε ^ 2 / (1 + ε) ≤ dependenceFactor π P α := by
    linarith [(abs_le.mp
      (abs_dependenceFactor_sub_one_le_two_mul_sq hπ P hstat α hα_pos hε hsum_inf)).1]
  have ha := dependenceFactor_mul_weightedL2Norm_rootByChildren_lt hπ hπ_pos hP hα_nn hα_pos
    hC_pos hC_contract hε hC_sum hne
  have hmul : (1 - 2 * ε ^ 2 / (1 + ε)) *
      weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin d, (P c *ᵥ α c) i) - 1) <
      (1 + ε) * ∑ c : Fin d, C c * weightedL2Norm π (normLikelihood π (α c) - 1) :=
    (mul_le_mul_of_nonneg_right hD_ge (weightedL2Norm_nonneg _ _)).trans_lt ha
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos, mul_comm]
  exact hmul

end HadamardAndRootByChildren

/-! ### 5. Sharp Direct Single-Level Linear Bounds -/

section SharpDirectBounds

private lemma one_add_sum_le_prod_one_add {α : Type*} (A : Finset α) {u : α → ℝ}
    (hu : ∀ c ∈ A, 0 ≤ u c) :
    1 + ∑ c ∈ A, u c ≤ ∏ c ∈ A, (1 + u c) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 : 0 ≤ u a := hu a (mem_insert_self a B)
    have hB0 : 0 ≤ ∑ c ∈ B, u c := sum_nonneg fun c hc ↦ hu c (mem_insert_of_mem hc)
    have hih := ih fun c hc ↦ hu c (mem_insert_of_mem hc)
    nlinarith [mul_nonneg ha0 hB0]

private lemma one_sub_sum_le_prod_one_sub {α : Type*} (A : Finset α) {v : α → ℝ}
    (hv0 : ∀ c ∈ A, 0 ≤ v c) (hv1 : ∀ c ∈ A, v c ≤ 1) :
    1 - ∑ c ∈ A, v c ≤ ∏ c ∈ A, (1 - v c) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a B ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 : 0 ≤ v a := hv0 a (mem_insert_self a B)
    have ha1 : 0 ≤ 1 - v a := sub_nonneg.mpr (hv1 a (mem_insert_self a B))
    have hB0 : 0 ≤ ∑ c ∈ B, v c := sum_nonneg fun c hc ↦ hv0 c (mem_insert_of_mem hc)
    have hih := ih (fun c hc ↦ hv0 c (mem_insert_of_mem hc))
      (fun c hc ↦ hv1 c (mem_insert_of_mem hc))
    nlinarith [mul_nonneg ha0 hB0]

/-- Bernoulli–Weierstrass lower bound: for any `x : Fin k → ℝ` with `∑ c, |x c| ≤ 1`,
`3 / 4 + ∑ c, x c ≤ ∏ c, (1 + x c)` (splitting into positive and negative coordinates). -/
theorem three_quarters_add_sum_le_prod_one_add {k : ℕ} {x : Fin k → ℝ}
    (hx : ∑ c : Fin k, |x c| ≤ 1) :
    3 / 4 + ∑ c : Fin k, x c ≤ ∏ c : Fin k, (1 + x c) := by
  set P : Finset (Fin k) := univ.filter (fun c ↦ 0 ≤ x c)
  set N : Finset (Fin k) := univ.filter (fun c ↦ x c < 0)
  have hdisj : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
  have hunion : P ∪ N = univ := by
    ext c
    simp only [P, N, mem_union, mem_filter, mem_univ, true_and]
    exact iff_of_true (le_or_gt 0 (x c)) trivial
  set p : ℝ := ∑ c ∈ P, x c
  set q : ℝ := ∑ c ∈ N, (-x c)
  have hp_nn : 0 ≤ p := sum_nonneg fun c hc ↦ (mem_filter.mp hc).2
  have hq_nn : 0 ≤ q := sum_nonneg fun c hc ↦ by linarith [(mem_filter.mp hc).2]
  have hpq_sum : p + q ≤ 1 := by
    have heq : p + q = ∑ c : Fin k, |x c| := by
      rw [← hunion, sum_union hdisj]
      congr 1
      · exact sum_congr rfl fun c hc ↦ (abs_of_nonneg (mem_filter.mp hc).2).symm
      · exact sum_congr rfl fun c hc ↦ (abs_of_neg (mem_filter.mp hc).2).symm
    linarith
  have hpq_diff : p - q = ∑ c : Fin k, x c := by
    rw [← hunion, sum_union hdisj]
    simp only [p, q, sum_neg_distrib, sub_neg_eq_add]
  have hP_prod : 1 + p ≤ ∏ c ∈ P, (1 + x c) :=
    one_add_sum_le_prod_one_add P fun c hc ↦ (mem_filter.mp hc).2
  have hN_prod : 1 - q ≤ ∏ c ∈ N, (1 + x c) := by
    have hv1 : ∀ c ∈ N, -x c ≤ 1 := fun c hc ↦ by
      have habs : -x c = |x c| := (abs_of_neg (mem_filter.mp hc).2).symm
      rw [habs]
      exact (single_le_sum (f := fun j : Fin k ↦ |x j|)
        (fun _ _ ↦ abs_nonneg _) (mem_univ c)).trans hx
    have h := one_sub_sum_le_prod_one_sub N (v := fun c ↦ -x c)
      (fun c hc ↦ by linarith [(mem_filter.mp hc).2]) hv1
    simpa only [q, sub_neg_eq_add] using h
  have hprod_eq : ∏ c : Fin k, (1 + x c) = (∏ c ∈ P, (1 + x c)) * (∏ c ∈ N, (1 + x c)) := by
    rw [← hunion, prod_union hdisj]
  rw [hprod_eq]
  have hmul : (1 + p) * (1 - q) ≤ (∏ c ∈ P, (1 + x c)) * (∏ c ∈ N, (1 + x c)) :=
    mul_le_mul hP_prod hN_prod (by linarith) (by linarith)
  have hpq_quad : 4 * (p * q) ≤ 1 := by
    have h1 : 4 * (p * q) ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
    have h2 : (p + q) ^ 2 ≤ 1 := by nlinarith
    linarith
  nlinarith

/-- Bernoulli–Weierstrass lower bound `3 / 4 ≤ ∏ c, (1 + x c)` when `∑ c, |x c| ≤ 1` and
`0 ≤ ∑ c, x c`. -/
theorem three_quarters_le_prod_one_add {k : ℕ} {x : Fin k → ℝ}
    (hx : ∑ c : Fin k, |x c| ≤ 1) (hmean : 0 ≤ ∑ c : Fin k, x c) :
    3 / 4 ≤ ∏ c : Fin k, (1 + x c) :=
  by linarith [three_quarters_add_sum_le_prod_one_add hx]

private lemma exp_sub_one_le_secant {s B : ℝ} (hB : 0 < B) (hs0 : 0 ≤ s) (hsB : s ≤ B) :
    Real.exp s - 1 ≤ ((Real.exp B - 1) / B) * s := by
  have ha : 0 ≤ 1 - s / B := sub_nonneg.mpr ((div_le_one hB).mpr hsB)
  have hb : 0 ≤ s / B := div_nonneg hs0 hB.le
  have hab : (1 - s / B) + s / B = 1 := sub_add_cancel 1 (s / B)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ B) ha hb hab
  simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ hB.ne', Real.exp_zero,
    mul_one] at hconv
  have hsec : 1 - s / B + s / B * Real.exp B - 1 = (Real.exp B - 1) / B * s := by
    field_simp [hB.ne']; ring
  linarith

variable {S : Type*} [Fintype S]

private lemma dependenceFactor_mul_weightedL2Norm_le_exp_secant [Nontrivial S] {k : ℕ}
    {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin k → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) {α : Fin k → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin k → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    {B : ℝ} (hB : 0 < B)
    (hC_sum : ∑ c : Fin k, C c ≤
      B * (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π))) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin k, (P c *ᵥ α c) i) - 1) ≤
      ((Real.exp B - 1) / B) *
        ∑ c : Fin k, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  obtain ⟨hsum_l2, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos hC_nn hC_contract
      (by linarith : ∑ c : Fin k, C c ≤
        (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) * B)
  set m : Fin k → S → ℝ := fun c ↦ P c *ᵥ normLikelihood π (α c) - 1
  set κ : ℝ := (Real.exp B - 1) / B
  have hκ_pos : 0 < κ := div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hB)) hB
  refine (dependenceFactor_mul_weightedL2Norm_le_prod_sub_one hπ hP hα_nn hα_pos).trans ?_
  have hpt : ∀ i : S, |(∏ c : Fin k, (1 + m c i)) - 1| ≤
      (κ • ∑ c : Fin k, fun j : S ↦ |m c j|) i := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    set Si : ℝ := ∑ c : Fin k, |m c i|
    have hSi_nn : 0 ≤ Si := sum_nonneg fun c _ ↦ abs_nonneg _
    have hSi_le : Si ≤ B := (sum_le_sum fun c _ ↦ by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (m c) i).trans hsum_inf
    exact (abs_prod_one_add_sub_one_le _).trans
      ((sub_le_sub_right (prod_one_add_le_exp_sum fun c ↦ abs_nonneg _) 1).trans
        (exp_sub_one_le_secant hB hSi_nn hSi_le))
  calc weightedL2Norm π (fun i ↦ (∏ c : Fin k, (1 + m c i)) - 1)
      ≤ weightedL2Norm π (κ • ∑ c : Fin k, fun j : S ↦ |m c j|) :=
        weightedL2Norm_mono_abs hπ.nonneg hpt
    _ = κ * weightedL2Norm π (∑ c : Fin k, fun j : S ↦ |m c j|) := by
        rw [weightedL2Norm_smul, abs_of_pos hκ_pos]
    _ ≤ κ * ∑ c : Fin k, weightedL2Norm π (fun j : S ↦ |m c j|) :=
        mul_le_mul_of_nonneg_left (weightedL2Norm_sum_le hπ.nonneg _ _) hκ_pos.le
    _ = κ * ∑ c : Fin k, weightedL2Norm π (m c) := by
        congr 1; refine sum_congr rfl fun c _ ↦ by simp only [weightedL2Norm_def, sq_abs]
    _ ≤ κ * ∑ c : Fin k, C c * weightedL2Norm π (normLikelihood π (α c) - 1) :=
        mul_le_mul_of_nonneg_left hsum_l2 hκ_pos.le

/-- Sharp dependence-factor lower bound `3 / 4 ≤ D(∂)` (and positivity `0 < ρ ⬝ᵥ π`) under the
single-level bound `∑ c, C c ≤ π_min / √(1 - π_min)`. -/
theorem three_quarters_le_dependenceFactor_of_sum_le [Nontrivial S] {k : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin k → Matrix S S ℝ}
    (hstat : ∀ c, IsStationaryMeasure (P c) π) {α : Fin k → S → ℝ}
    (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin k → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    (hC_sum : ∑ c : Fin k, C c ≤
      univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) :
    3 / 4 ≤ dependenceFactor π P α ∧
      0 < (fun i ↦ ∏ c : Fin k, (P c *ᵥ α c) i) ⬝ᵥ π := by
  obtain ⟨_, hsum_inf⟩ :=
    sum_norm_mulVec_sub_one_le hπ hπ_pos hα_nn hα_pos hC_nn hC_contract
      (by linarith : ∑ c : Fin k, C c ≤
        (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) * 1)
  set m : Fin k → S → ℝ := fun c ↦ P c *ᵥ normLikelihood π (α c) - 1
  have hm_mean : ∀ c : Fin k, ∑ i : S, π i * m c i = 0 := fun c ↦ by
    simp only [m, Pi.sub_apply, Pi.one_apply, mul_sub, mul_one, sum_sub_distrib, hπ.sum_eq_one]
    have hdot : (P c *ᵥ normLikelihood π (α c)) ⬝ᵥ π = 1 := by
      rw [mulVec_dotProduct_stationary (hstat c),
        (isNormalizedLikelihood_iff _ _).mp
          (isNormalizedLikelihood_normLikelihood (hα_nn c) (hα_pos c)) |>.2]
    rw [show ∑ i : S, π i * (P c *ᵥ normLikelihood π (α c)) i =
        (P c *ᵥ normLikelihood π (α c)) ⬝ᵥ π from sum_congr rfl fun _ _ ↦ mul_comm _ _,
      hdot, sub_self]
  have hD : 3 / 4 ≤ dependenceFactor π P α := by
    rw [dependenceFactor_eq_sum_prod_one_add]
    have hpt : ∀ i : S, π i * (3 / 4 + ∑ c : Fin k, m c i) ≤
        π i * ∏ c : Fin k, (1 + m c i) := fun i ↦ by
      refine mul_le_mul_of_nonneg_left (three_quarters_add_sum_le_prod_one_add ?_) (hπ.nonneg i)
      exact (sum_le_sum fun c _ ↦ by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (m c) i).trans hsum_inf
    calc (3 / 4 : ℝ)
        = (∑ i : S, π i) * (3 / 4) + ∑ c : Fin k, ∑ i : S, π i * m c i := by
          simp [hπ.sum_eq_one, hm_mean]
      _ = ∑ i : S, π i * (3 / 4 + ∑ c : Fin k, m c i) := by
          rw [sum_mul, ← sum_comm, ← sum_add_distrib]
          exact sum_congr rfl fun i _ ↦ by rw [mul_add, mul_sum]
      _ ≤ ∑ i : S, π i * ∏ c : Fin k, (1 + m c i) := sum_le_sum fun i _ ↦ hpt i
  refine ⟨hD, ?_⟩
  rw [dotProduct_prod_mulVec_eq_dependenceFactor_mul_indepProb π P α hα_pos]
  exact mul_pos (by linarith) (indepProb_pos hα_pos)

/-- Sharp direct single-level root-by-children contraction with factor
`4 * (Real.exp 1 - 1) / 3` whenever `∑ c, C c ≤ π_min / √(1 - π_min)`. -/
theorem weightedL2Norm_rootByChildren_direct_le [Nontrivial S] {k : ℕ} {π : S → ℝ}
    (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) {P : Fin k → Matrix S S ℝ}
    (hP : ∀ c, IsStochasticMatrix (P c)) (hstat : ∀ c, IsStationaryMeasure (P c) π)
    {α : Fin k → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin k → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    (hC_sum : ∑ c : Fin k, C c ≤
      univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)) :
    weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin k, (P c *ᵥ α c) i) - 1) ≤
      (4 * (Real.exp 1 - 1) / 3) *
        ∑ c : Fin k, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  have hD := (three_quarters_le_dependenceFactor_of_sum_le hπ hπ_pos hstat hα_nn hα_pos
    hC_nn hC_contract hC_sum).1
  have hexp := dependenceFactor_mul_weightedL2Norm_le_exp_secant hπ hπ_pos hP hα_nn hα_pos
    hC_nn hC_contract zero_lt_one
    (by linarith : ∑ c : Fin k, C c ≤
      1 * (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π)))
  have hmul : (3 / 4 : ℝ) *
      weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin k, (P c *ᵥ α c) i) - 1) ≤
      (Real.exp 1 - 1) * ∑ c : Fin k, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
    refine (mul_le_mul_of_nonneg_right hD (weightedL2Norm_nonneg _ _)).trans ?_
    simpa using hexp
  linarith

/-- Sharp direct expectation-step linear bound with factor `5 * (Real.exp (8 / 5) - 1) / 8`
whenever `∑ c, C c ≤ (8 / 5) * (π_min / √(1 - π_min))`. -/
theorem dependenceFactor_mul_weightedL2Norm_rootByChildren_eight_fifths_le [Nontrivial S]
    {k : ℕ} {π : S → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    {P : Fin k → Matrix S S ℝ} (hP : ∀ c, IsStochasticMatrix (P c))
    {α : Fin k → S → ℝ} (hα_nn : ∀ c i, 0 ≤ α c i) (hα_pos : ∀ c, 0 < α c ⬝ᵥ π)
    {C : Fin k → ℝ} (hC_nn : ∀ c, 0 ≤ C c)
    (hC_contract : ∀ c (v : S → ℝ), IsNormalizedLikelihood π v →
      weightedL2Norm π (P c *ᵥ v - 1) ≤ C c * weightedL2Norm π (v - 1))
    (hC_sum : ∑ c : Fin k, C c ≤
      (8 / 5 : ℝ) * (univ.inf' univ_nonempty π / Real.sqrt (1 - univ.inf' univ_nonempty π))) :
    dependenceFactor π P α *
        weightedL2Norm π (normLikelihood π (fun i ↦ ∏ c : Fin k, (P c *ᵥ α c) i) - 1) ≤
      (5 * (Real.exp (8 / 5) - 1) / 8) *
        ∑ c : Fin k, C c * weightedL2Norm π (normLikelihood π (α c) - 1) := by
  have hexp := dependenceFactor_mul_weightedL2Norm_le_exp_secant hπ hπ_pos hP hα_nn hα_pos
    hC_nn hC_contract (by norm_num : (0 : ℝ) < 8 / 5) hC_sum
  refine hexp.trans_eq ?_
  ring

end SharpDirectBounds

end Papers.arxiv_2204_10618

