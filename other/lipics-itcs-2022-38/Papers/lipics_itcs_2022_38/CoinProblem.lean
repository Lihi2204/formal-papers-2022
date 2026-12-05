module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brynmor Chapman and R. Ryan Williams,
   "Smaller ACC0 Circuits for Symmetric Functions", lipics-itcs-2022-38, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.38. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_38.CoinTreeBase
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Coin Problem Circuits (Lemma 14) and Probabilistic Symmetric Circuit Assembly

This module formalizes **Lemma 14** of *Smaller ACC0 Circuits for Symmetric Functions*
(Amano-style alternating `AND`/`OR` circuits for the coin / weight-separation problem `D_{i, j}`),
together with:

* `lemma14_depth2_deterministic_lower_bound`: a compiling witness showing that a literal
  deterministic depth-2 `AND`-of-`OR` (CNF) circuit separating Hamming weight `3m` from `m` on `4m`
  inputs requires at least `(4 / 3) ^ m` clauses, motivating the randomized one-sided-amplified
  formulation used in Section 4;
* `lemma14_randomized_coin_problem`: for every depth `d ≥ 2`, `n ≥ 1`, and distinct weights
  `i, j ≤ n`, an explicit finite uniform distribution of depth-`d` `AC⁰` circuits with `AND` at the
  output and size `exp(O_d(((n / |i - j|) * log(n + 2)) ^ (1 / (d - 1)) + log(n + 2)))` accepting
  every weight-`i` input with probability at least `1 - 1 / (4 * n)` and accepting every weight-`j`
  input with probability at most `exp(-7 * n)`;
* `exists_combined_symmetric_circuit`: the Section 4 probabilistic assembly `⋁_i ⋁_{t=1}^{2n}`
  that collapses root `AND` gates and applies a union bound over all `2^n` inputs to yield a
  deterministic `AC⁰[m]` circuit of depth `≤ d` computing any symmetric Boolean function.
-/

open scoped BigOperators
open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace Papers.lipics_itcs_2022_38

/-! ### Part 7: Inductive Amano Layer Builder and Lemma 14 -/

/-- Recursive Amano layer builder: given `r ≥ 1`, `topAnd : Bool`, and parameter `B ≥ 2`, builds a
fan-in schedule `fanin : Fin r → ℕ` whose acceptance probabilities on weights `i` and `j` keep the
active small probability `u` in `[e^{-6B}, e^{-B}]`, keep each fan-in `≤ ⌈e^{7B + 1}⌉`, and amplify
the log-ratio to at least `min (B / 2) ((B / 2) ^ (r - 1) * (2 * B * ε))`. -/
private theorem exists_amano_layers {n : ℕ} (hn : 1 ≤ n) {i j : ℕ}
    (hi : i ≤ n) (hj : j ≤ n) (hij : i ≠ j) {B : ℕ} (hB2 : 2 ≤ B) :
    let Δ : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
    let ε : ℝ := (Δ : ℝ) / (4 * (n : ℝ))
    let leafMap := recenteredLeafMap hn i j
    ∀ (r : ℕ) (_hr : 1 ≤ r) (topAnd : Bool),
      ∃ (fanin : Fin r → ℕ) (pi pj : ℝ),
        (∀ x : BitString n, BitString.weight x = i →
          acceptProb (TreeSpace n r fanin) (fun ω => evalTreeSpace leafMap topAnd fanin ω x) = pi) ∧
        (∀ x : BitString n, BitString.weight x = j →
          acceptProb (TreeSpace n r fanin) (fun ω => evalTreeSpace leafMap topAnd fanin ω x) = pj) ∧
        (∀ s : Fin r, (fanin s : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1)) ∧
        0 < pi ∧ pi < 1 ∧ 0 < pj ∧ pj < 1 ∧
        (let u := if topAnd then pi else 1 - pi
         let v := if topAnd then pj else 1 - pj
         let ratio := if topAnd then u / v else v / u
         Real.exp (-6 * (B : ℝ)) ≤ u ∧ u ≤ Real.exp (-(B : ℝ)) ∧
         Real.exp (min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ (r - 1) * (2 * (B : ℝ) * ε))) ≤ ratio) := by
  intro Δ ε leafMap r hr topAnd
  have hΔ1 : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔn : Δ ≤ n := by dsimp only [Δ]; omega
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact div_pos (Nat.cast_pos.2 (by omega)) (by positivity)
  have hε_le : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_iff₀ (by positivity)]
    have : (Δ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hΔn
    linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
  induction r generalizing topAnd with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero =>
      -- Base layer (`r = 1`): fan-in `4 * B`.
      let fanin : Fin 1 → ℕ := fun _ => 4 * B
      have hleaf := acceptProb_recenteredLeafMap hn hi hj hij
      have hfanin_le : ∀ s : Fin 1, (fanin s : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1) := fun _ => by
        have h1 : (4 * B : ℝ) ≤ 7 * (B : ℝ) + 1 := by linarith
        have h2 := Real.add_one_le_exp (7 * (B : ℝ) + 1)
        dsimp only [fanin]
        push_cast
        linarith
      have hratio_step : Real.exp (2 * (B : ℝ) * ε) ≤ ((1 / 2 + ε) / (1 / 2 - ε)) ^ (4 * B) := by
        have h1 : Real.exp (2 * ε) ≤ (1 / 2 + ε) / (1 / 2 - ε) := by
          have := exp_sub_le_div_one_sub (x := 1 / 2 - ε) (y := 1 / 2 + ε) (by linarith)
            (by linarith) (by linarith)
          convert this using 1 <;> ring
        calc Real.exp (2 * (B : ℝ) * ε)
            ≤ Real.exp (8 * (B : ℝ) * ε) := Real.exp_le_exp.2 (by nlinarith)
          _ = Real.exp ((4 * B : ℕ) * (2 * ε)) := by push_cast; congr 1; ring
          _ = (Real.exp (2 * ε)) ^ (4 * B) := Real.exp_nat_mul (2 * ε) (4 * B)
          _ ≤ ((1 / 2 + ε) / (1 / 2 - ε)) ^ (4 * B) :=
              pow_le_pow_left₀ (Real.exp_pos _).le h1 (4 * B)
      have hmin_le : Real.exp (min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ 0 * (2 * (B : ℝ) * ε))) ≤
          Real.exp (2 * (B : ℝ) * ε) := by
        rw [pow_zero, one_mul]
        exact Real.exp_le_exp.2 (min_le_right _ _)
      cases topAnd
      · -- `topAnd = false`: `OR` of `4 * B` leaves.
        let pi := 1 - (1 / 2 - ε) ^ (4 * B)
        let pj := 1 - (1 / 2 + ε) ^ (4 * B)
        refine ⟨fanin, pi, pj, ?_, ?_, hfanin_le, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hwx
          have h1 := one_sub_acceptProb_treeSpace_succ_or hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n 0 (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x) = 1 / 2 + ε :=
            hleaf.1 x hwx
          rw [h2] at h1
          have hsub : 1 - (1 / 2 + ε) = 1 / 2 - ε := by ring
          rw [hsub] at h1
          dsimp only [pi, fanin] at *; linarith
        · intro x hwx
          have h1 := one_sub_acceptProb_treeSpace_succ_or hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n 0 (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x) = 1 / 2 - ε :=
            hleaf.2 x hwx
          rw [h2] at h1
          have hsub : 1 - (1 / 2 - ε) = 1 / 2 + ε := by ring
          rw [hsub] at h1
          dsimp only [pj, fanin] at *; linarith
        · dsimp only [pi]
          have : (1 / 2 - ε) ^ (4 * B) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
          linarith
        · dsimp only [pi]; have : 0 < (1 / 2 - ε) ^ (4 * B) := pow_pos (by linarith) _; linarith
        · dsimp only [pj]
          have : (1 / 2 + ε) ^ (4 * B) < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
          linarith
        · dsimp only [pj]; have : 0 < (1 / 2 + ε) ^ (4 * B) := pow_pos (by linarith) _; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte, pi, pj, sub_sub_cancel]
          refine ⟨?_, ?_, ?_⟩
          · calc Real.exp (-6 * (B : ℝ)) = (Real.exp (-6)) ^ B := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ ((1 / 4 : ℝ) ^ 4) ^ B :=
                  pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_six_le_one_fourth_pow_four B
              _ = (1 / 4 : ℝ) ^ (4 * B) := by rw [← pow_mul]
              _ ≤ (1 / 2 - ε) ^ (4 * B) := pow_le_pow_left₀ (by norm_num) (by linarith) (4 * B)
          · calc (1 / 2 - ε) ^ (4 * B) ≤ (3 / 4 : ℝ) ^ (4 * B) :=
                  pow_le_pow_left₀ (by linarith) (by linarith) (4 * B)
              _ = ((3 / 4 : ℝ) ^ 4) ^ B := by rw [pow_mul]
              _ ≤ (Real.exp (-1)) ^ B :=
                  pow_le_pow_left₀ (by positivity) three_fourths_pow_four_le_exp_neg_one B
              _ = Real.exp (-(B : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          · rw [← div_pow]
            exact hmin_le.trans hratio_step
      · -- `topAnd = true`: `AND` of `4 * B` leaves.
        let pi := (1 / 2 + ε) ^ (4 * B)
        let pj := (1 / 2 - ε) ^ (4 * B)
        refine ⟨fanin, pi, pj, ?_, ?_, hfanin_le, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hwx
          have h1 := acceptProb_treeSpace_succ_and hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n 0 (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x) = 1 / 2 + ε :=
            hleaf.1 x hwx
          rw [h2] at h1; exact h1
        · intro x hwx
          have h1 := acceptProb_treeSpace_succ_and hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n 0 (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x) = 1 / 2 - ε :=
            hleaf.2 x hwx
          rw [h2] at h1; exact h1
        · exact pow_pos (by linarith) _
        · exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
        · exact pow_pos (by linarith) _
        · exact pow_lt_one₀ (by linarith) (by linarith) (by omega)
        · simp only [↓reduceIte, pi, pj]
          refine ⟨?_, ?_, ?_⟩
          · calc Real.exp (-6 * (B : ℝ)) = (Real.exp (-6)) ^ B := by
                  rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ ((1 / 4 : ℝ) ^ 4) ^ B :=
                  pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_six_le_one_fourth_pow_four B
              _ = (1 / 4 : ℝ) ^ (4 * B) := by rw [← pow_mul]
              _ ≤ (1 / 2 + ε) ^ (4 * B) := pow_le_pow_left₀ (by norm_num) (by linarith) (4 * B)
          · calc (1 / 2 + ε) ^ (4 * B) ≤ (3 / 4 : ℝ) ^ (4 * B) :=
                  pow_le_pow_left₀ (by linarith) (by linarith) (4 * B)
              _ = ((3 / 4 : ℝ) ^ 4) ^ B := by rw [pow_mul]
              _ ≤ (Real.exp (-1)) ^ B :=
                  pow_le_pow_left₀ (by positivity) three_fourths_pow_four_le_exp_neg_one B
              _ = Real.exp (-(B : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          · rw [← div_pow]
            exact hmin_le.trans hratio_step
    | succ r =>
      -- Inductive step from `r + 1` to `r + 2`.
      obtain ⟨faninPrev, piP, pjP, hpiP, hpjP, hfanP, hpiP0, hpiP1, hpjP0, hpjP1,
        huP_lo, huP_hi, hratP⟩ := ih (by omega) (!topAnd)
      let uP := if !topAnd then piP else 1 - piP
      let vP := if !topAnd then pjP else 1 - pjP
      have huP_pos : 0 < uP := lt_of_lt_of_le (Real.exp_pos _) huP_lo
      have huP_le_half : uP ≤ 1 / 2 := by
        have h1 : Real.exp (-(B : ℝ)) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
        have h2 : Real.exp (-2) ≤ 1 / 2 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h4 : (4 : ℝ) ≤ Real.exp 2 := by
            have := mul_le_mul he he (by norm_num) (Real.exp_pos 1).le
            rw [← Real.exp_add] at this; norm_num at this; exact this
          rw [Real.exp_neg]
          calc (Real.exp 2)⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
            _ ≤ 1 / 2 := by norm_num
        exact huP_hi.trans (h1.trans h2)
      let w : ℕ := Nat.ceil ((B : ℝ) / uP)
      have hw_pos : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h0 => by
        have : (B : ℝ) / uP ≤ 0 := by simpa [w, h0] using (Nat.le_ceil ((B : ℝ) / uP))
        linarith [div_pos hB_pos huP_pos]
      have hwu_ge : (B : ℝ) ≤ (w : ℝ) * uP := by
        have := Nat.le_ceil ((B : ℝ) / uP)
        exact (div_le_iff₀ huP_pos).1 this
      have hwu_le : (w : ℝ) * uP ≤ (B : ℝ) + 1 := by
        have hlt : (w : ℝ) < (B : ℝ) / uP + 1 := Nat.ceil_lt_add_one (div_pos hB_pos huP_pos).le
        have hmul : (w : ℝ) * uP < ((B : ℝ) / uP + 1) * uP :=
          mul_lt_mul_of_pos_right hlt huP_pos
        rw [add_mul, div_mul_cancel₀ _ huP_pos.ne', one_mul] at hmul
        linarith
      have hw_exp : (w : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1) := by
        have hlt : (w : ℝ) ≤ (B : ℝ) / uP + 1 :=
          (Nat.ceil_lt_add_one (div_pos hB_pos huP_pos).le).le
        have hinv : 1 / uP ≤ Real.exp (6 * (B : ℝ)) := by
          rw [div_le_iff₀ huP_pos]
          have := mul_le_mul_of_nonneg_left huP_lo (Real.exp_pos (6 * (B : ℝ))).le
          rw [← Real.exp_add, show 6 * (B : ℝ) + -6 * (B : ℝ) = 0 by ring, Real.exp_zero] at this
          linarith
        have hB_exp : (B : ℝ) + 1 ≤ Real.exp ((B : ℝ) + 1) := by
          linarith [Real.add_one_le_exp ((B : ℝ) + 1)]
        have h1_exp : (1 : ℝ) ≤ Real.exp (6 * (B : ℝ)) := Real.one_le_exp (by positivity)
        calc (w : ℝ) ≤ (B : ℝ) * (1 / uP) + 1 := by rw [mul_one_div]; exact hlt
          _ ≤ (B : ℝ) * Real.exp (6 * (B : ℝ)) + 1 * Real.exp (6 * (B : ℝ)) := by nlinarith
          _ = ((B : ℝ) + 1) * Real.exp (6 * (B : ℝ)) := by ring
          _ ≤ Real.exp ((B : ℝ) + 1) * Real.exp (6 * (B : ℝ)) :=
              mul_le_mul_of_nonneg_right hB_exp (Real.exp_pos _).le
          _ = Real.exp (7 * (B : ℝ) + 1) := by rw [← Real.exp_add]; congr 1; ring
      let fanin : Fin (r + 2) → ℕ := Fin.snoc faninPrev w
      have hfanin_init : (fun s : Fin (r + 1) => fanin s.castSucc) = faninPrev := by
        funext s; simp [fanin]
      have hfanin_last : fanin (Fin.last (r + 1)) = w := by simp [fanin]
      have hfan_all : ∀ s : Fin (r + 2), (fanin s : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1) := fun s => by
        refine Fin.lastCases ?_ (fun s' => ?_) s
        · rw [hfanin_last]; exact hw_exp
        · rw [show fanin s'.castSucc = faninPrev s' by simp [fanin]]
          exact hfanP s'
      have hu_new_hi : (1 - uP) ^ w ≤ Real.exp (-(B : ℝ)) := by
        have h1 : 1 - uP ≤ Real.exp (-uP) := by linarith [Real.add_one_le_exp (-uP)]
        calc (1 - uP) ^ w ≤ (Real.exp (-uP)) ^ w := pow_le_pow_left₀ (by linarith) h1 w
          _ = Real.exp (-((w : ℝ) * uP)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(B : ℝ)) := Real.exp_le_exp.2 (by linarith)
      have hu_new_lo : Real.exp (-6 * (B : ℝ)) ≤ (1 - uP) ^ w := by
        have h1 := exp_neg_two_mul_le_one_sub huP_pos.le huP_le_half
        calc Real.exp (-6 * (B : ℝ))
            ≤ Real.exp (-2 * ((B : ℝ) + 1)) := Real.exp_le_exp.2 (by linarith)
          _ ≤ Real.exp (-2 * ((w : ℝ) * uP)) := Real.exp_le_exp.2 (by linarith)
          _ = (Real.exp (-2 * uP)) ^ w := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ (1 - uP) ^ w := pow_le_pow_left₀ (Real.exp_pos _).le h1 w
      set γPrev := min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ r * (2 * (B : ℝ) * ε))
      have hγPrev_nn : 0 ≤ γPrev := le_min (by positivity) (by positivity)
      have hγ_step : min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ (r + 1) * (2 * (B : ℝ) * ε)) ≤
          (B : ℝ) * min (1 / 2 : ℝ) (γPrev / 2) := by
        have hB1 : (1 : ℝ) ≤ (B : ℝ) / 2 := by linarith
        by_cases hle : (B : ℝ) / 2 ≤ ((B : ℝ) / 2) ^ r * (2 * (B : ℝ) * ε)
        · have hγeq : γPrev = (B : ℝ) / 2 := min_eq_left hle
          have hmin : min (1 / 2 : ℝ) (γPrev / 2) = 1 / 2 := min_eq_left (by linarith)
          rw [hmin]
          exact (min_le_left _ _).trans_eq (by ring)
        · have hγeq : γPrev = ((B : ℝ) / 2) ^ r * (2 * (B : ℝ) * ε) :=
          min_eq_right (le_of_not_ge hle)
          rcases le_total (1 / 2 : ℝ) (γPrev / 2) with h1 | h1
          · rw [min_eq_left h1]
            exact (min_le_left _ _).trans_eq (by ring)
          · rw [min_eq_right h1]
            refine (min_le_right _ _).trans_eq ?_
            rw [hγeq, pow_succ]; ring
      cases topAnd
      · -- `topAnd = false` (`OR` on top of `AND`, so `!topAnd = true`).
        simp only [Bool.not_false, ↓reduceIte] at huP_lo huP_hi hratP
        have huP_eq : uP = piP := rfl
        rw [huP_eq] at hwu_ge
        let pi := 1 - (1 - piP) ^ w
        let pj := 1 - (1 - pjP) ^ w
        refine ⟨fanin, pi, pj, ?_, ?_, hfan_all, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hwx
          have h1 := one_sub_acceptProb_treeSpace_succ_or hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n (r + 1) (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x) = piP := by
            rw [hfanin_init]; exact hpiP x hwx
          rw [h2, hfanin_last] at h1
          dsimp only [pi]; linarith
        · intro x hwx
          have h1 := one_sub_acceptProb_treeSpace_succ_or hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n (r + 1) (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap true (fun s => fanin s.castSucc) ω x) = pjP := by
            rw [hfanin_init]; exact hpjP x hwx
          rw [h2, hfanin_last] at h1
          dsimp only [pj]; linarith
        · dsimp only [pi]
          have : (1 - piP) ^ w < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
          linarith
        · dsimp only [pi]; have : 0 < (1 - piP) ^ w := pow_pos (by linarith) _; linarith
        · dsimp only [pj]
          have : (1 - pjP) ^ w < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
          linarith
        · dsimp only [pj]; have : 0 < (1 - pjP) ^ w := pow_pos (by linarith) _; linarith
        · simp only [Bool.false_eq_true, ↓reduceIte, pi, pj, sub_sub_cancel, Nat.add_sub_cancel]
          refine ⟨hu_new_lo, hu_new_hi, ?_⟩
          have hpj_le : pjP ≤ piP * Real.exp (-γPrev) := by
            simp only [Nat.add_sub_cancel] at hratP
            have h1 := (le_div_iff₀ hpjP0).1 hratP
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-γPrev)).le
            rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
            exact h2
          have hdiff : piP * (1 - Real.exp (-γPrev)) ≤ piP - pjP := by linarith
          have hpj_le_pi : pjP ≤ piP := by
            have : Real.exp (-γPrev) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
            nlinarith
          have hstep := exp_sub_le_div_one_sub hpjP0.le hpj_le_pi hpiP1
          have hpow : Real.exp ((w : ℝ) * (piP - pjP)) ≤ ((1 - pjP) / (1 - piP)) ^ w := by
            calc Real.exp ((w : ℝ) * (piP - pjP))
                = (Real.exp (piP - pjP)) ^ w := Real.exp_nat_mul _ w
              _ ≤ ((1 - pjP) / (1 - piP)) ^ w :=
                  pow_le_pow_left₀ (Real.exp_pos _).le hstep w
          rw [← div_pow]
          refine (Real.exp_le_exp.2 ?_).trans hpow
          calc min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ (r + 1) * (2 * (B : ℝ) * ε))
              ≤ (B : ℝ) * min (1 / 2 : ℝ) (γPrev / 2) := hγ_step
            _ ≤ (B : ℝ) * (1 - Real.exp (-γPrev)) :=
                mul_le_mul_of_nonneg_left (one_sub_exp_neg_ge_min hγPrev_nn) hB_pos.le
            _ ≤ ((w : ℝ) * piP) * (1 - Real.exp (-γPrev)) :=
                mul_le_mul_of_nonneg_right hwu_ge (by linarith [Real.exp_le_one_iff.2 (show -γPrev ≤
                  0 by linarith)])
            _ = (w : ℝ) * (piP * (1 - Real.exp (-γPrev))) := by ring
            _ ≤ (w : ℝ) * (piP - pjP) := mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg w)
      · -- `topAnd = true` (`AND` on top of `OR`, so `!topAnd = false`).
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at huP_lo huP_hi hratP
        have huP_eq : uP = 1 - piP := rfl
        have hvP_eq : vP = 1 - pjP := rfl
        let pi := piP ^ w
        let pj := pjP ^ w
        refine ⟨fanin, pi, pj, ?_, ?_, hfan_all, ?_, ?_, ?_, ?_, ?_⟩
        · intro x hwx
          have h1 := acceptProb_treeSpace_succ_and hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n (r + 1) (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x) = piP := by
            rw [hfanin_init]; exact hpiP x hwx
          rw [h2, hfanin_last] at h1; exact h1
        · intro x hwx
          have h1 := acceptProb_treeSpace_succ_and hn leafMap fanin x
          have h2 : acceptProb (TreeSpace n (r + 1) (fun s => fanin s.castSucc))
              (fun ω => evalTreeSpace leafMap false (fun s => fanin s.castSucc) ω x) = pjP := by
            rw [hfanin_init]; exact hpjP x hwx
          rw [h2, hfanin_last] at h1; exact h1
        · exact pow_pos hpiP0 _
        · exact pow_lt_one₀ hpiP0.le hpiP1 (by omega)
        · exact pow_pos hpjP0 _
        · exact pow_lt_one₀ hpjP0.le hpjP1 (by omega)
        · simp only [↓reduceIte, pi, pj, Nat.add_sub_cancel]
          have hpiP_eq : piP = 1 - uP := by rw [huP_eq]; ring
          have hpjP_eq : pjP = 1 - vP := by rw [hvP_eq]; ring
          rw [hpiP_eq]
          refine ⟨hu_new_lo, hu_new_hi, ?_⟩
          rw [hpjP_eq, ← div_pow]
          have hvP_ge : uP * Real.exp γPrev ≤ vP := by
            simp only [Nat.add_sub_cancel] at hratP
            rw [huP_eq, hvP_eq]
            have h1 := (le_div_iff₀ (show 0 < 1 - piP by linarith)).1 hratP
            linarith
          have huP_le_vP : uP ≤ vP := by
            have : (1 : ℝ) ≤ Real.exp γPrev := Real.one_le_exp hγPrev_nn
            nlinarith
          have hvP_lt1 : vP < 1 := by rw [hvP_eq]; linarith
          have hstep := exp_sub_le_div_one_sub huP_pos.le huP_le_vP hvP_lt1
          have hpow : Real.exp ((w : ℝ) * (vP - uP)) ≤ ((1 - uP) / (1 - vP)) ^ w := by
            calc Real.exp ((w : ℝ) * (vP - uP))
                = (Real.exp (vP - uP)) ^ w := Real.exp_nat_mul _ w
              _ ≤ ((1 - uP) / (1 - vP)) ^ w :=
                  pow_le_pow_left₀ (Real.exp_pos _).le hstep w
          refine (Real.exp_le_exp.2 ?_).trans hpow
          have hexp_sub : γPrev ≤ Real.exp γPrev - 1 := by linarith [Real.add_one_le_exp γPrev]
          have hmin_le : min (1 / 2 : ℝ) (γPrev / 2) ≤ Real.exp γPrev - 1 :=
            (min_le_right _ _).trans (by linarith)
          calc min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ (r + 1) * (2 * (B : ℝ) * ε))
              ≤ (B : ℝ) * min (1 / 2 : ℝ) (γPrev / 2) := hγ_step
            _ ≤ (B : ℝ) * (Real.exp γPrev - 1) := mul_le_mul_of_nonneg_left hmin_le hB_pos.le
            _ ≤ ((w : ℝ) * uP) * (Real.exp γPrev - 1) :=
                mul_le_mul_of_nonneg_right hwu_ge (by linarith)
            _ = (w : ℝ) * (uP * Real.exp γPrev - uP) := by ring
            _ ≤ (w : ℝ) * (vP - uP) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg w)

/-- **Lemma 14 (Randomized One-Sided-Amplified Coin Problem)**: For every depth `d ≥ 2`, `n ≥ 1`,
and distinct Hamming weights `i, j ≤ n`, there exists a finite nonempty uniform distribution `Ω` of
pure `AC⁰` circuits of `extGateCost`-depth `≤ d` with an `AND` gate at the root and size
`≤ exp(C * (((n / |i - j|) * log(n + 2)) ^ (1 / (d - 1)) + log(n + 2)))` (where `C` depends only
on `d`), such that:
* on every input `x` of weight `i`, the rejection probability is at most `1 / (4 * n)`;
* on every input `x` of weight `j`, the acceptance probability is at most `exp(-7 * n)`. -/
public theorem lemma14_randomized_coin_problem {d : ℕ} (hd2 : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n i j : ℕ}, 1 ≤ n → i ≤ n → j ≤ n → i ≠ j →
      let Δ : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
        (gBase : Ω → ℕ)
        (base : (ω : Ω) → Program Unbounded.extSignature n (gBase ω))
        (andLine : (ω : Ω) → Line Unbounded.extSignature n (gBase ω)),
        (∀ ω, ∃ ar, (andLine ω).op = .ac (.and ar)) ∧
        (∀ ω, ((gBase ω + 1 : ℕ) : ℝ) ≤
          Real.exp (C * (((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^
            (1 / ((d - 1 : ℕ) : ℝ)) + Real.log ((n + 2 : ℕ) : ℝ)))) ∧
        (∀ ω, (Program.gate (base ω) (andLine ω)).wireDepthsWith extGateCost
          (.gate (Fin.last (gBase ω))) ≤ d) ∧
        (∀ (extra : (m : ℕ) → BooleanFunction m) (x : BitString n), BitString.weight x = i →
          1 - acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace (Unbounded.extInterpretation extra) x
              (.gate (Fin.last (gBase ω)))) ≤ 1 / (4 * (n : ℝ))) ∧
        (∀ (extra : (m : ℕ) → BooleanFunction m) (x : BitString n), BitString.weight x = j →
          acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace (Unbounded.extInterpretation extra) x
              (.gate (Fin.last (gBase ω)))) ≤ Real.exp (-7 * (n : ℝ))) := by
  refine ⟨300 * (d : ℝ) + 50, by positivity, fun {n i j} hn hi hj hij => ?_⟩
  let Δ : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hΔ1 : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔn : Δ ≤ n := by dsimp only [Δ]; omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.2 (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    have he : Real.exp 1 ≤ ((n + 2 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ n + 2 by omega)
      linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((n + 2 : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  let ε : ℝ := (Δ : ℝ) / (4 * (n : ℝ))
  have hε_pos : 0 < ε := div_pos hΔ_pos (by positivity)
  let L : ℝ := 2 * Real.log ((n + 2 : ℕ) : ℝ) + 6
  have hL_pos : 0 < L := by positivity
  have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  let B_real : ℝ := max (2 * L) (2 * (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)))
  let B : ℕ := max 2 (Nat.ceil B_real)
  have hB2 : 2 ≤ B := le_max_left _ _
  have hB_ge_real : B_real ≤ (B : ℝ) :=
    (Nat.le_ceil B_real).trans (Nat.cast_le.2 (le_max_right _ _))
  have hB_ge_2L : 2 * L ≤ (B : ℝ) := (le_max_left _ _).trans hB_ge_real
  have hB_ge_rpow : 2 * (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (B : ℝ) :=
    (le_max_right _ _).trans hB_ge_real
  -- Build the bottom `d - 1` layers (ending in `OR`, i.e. `topAnd = false`).
  obtain ⟨faninPrev, piP, pjP, hpiP, hpjP, hfanP, hpiP0, hpiP1, hpjP0, hpjP1,
    huP_lo, huP_hi, hratP⟩ := exists_amano_layers hn hi hj hij hB2 (d - 1) (by omega) false
  simp only [Bool.false_eq_true, ↓reduceIte] at huP_lo huP_hi hratP
  let a : ℝ := 1 - piP
  let b : ℝ := 1 - pjP
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  -- Verify `a ≤ 1 / (8 * n)` and `b / a ≥ 64 * n ^ 2`.
  have hexp_L : 64 * (n : ℝ) ^ 2 ≤ Real.exp L := by
    have h64 : (64 : ℝ) ≤ Real.exp 6 := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hn2 : (n : ℝ) ^ 2 ≤ Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) := by
      have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
      rw [mul_comm, Real.exp_mul, Real.exp_log hn2_pos, Real.rpow_two]
      have hle : (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ n + 2 by omega)
      exact pow_le_pow_left₀ hn_pos.le hle 2
    calc 64 * (n : ℝ) ^ 2
        ≤ Real.exp 6 * Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) :=
          mul_le_mul h64 hn2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp L := by rw [← Real.exp_add]; congr 1; dsimp only [L]; ring
  have ha_le_8n : a ≤ 1 / (8 * (n : ℝ)) := by
    have h8n : 8 * (n : ℝ) ≤ Real.exp (B : ℝ) := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc 8 * (n : ℝ) ≤ 64 * (n : ℝ) ^ 2 := by nlinarith
        _ ≤ Real.exp L := hexp_L
        _ ≤ Real.exp (B : ℝ) := Real.exp_le_exp.2 (by linarith)
    calc a ≤ Real.exp (-(B : ℝ)) := huP_hi
      _ = (Real.exp (B : ℝ))⁻¹ := Real.exp_neg (B : ℝ)
      _ ≤ (8 * (n : ℝ))⁻¹ := inv_anti₀ (by positivity) h8n
      _ = 1 / (8 * (n : ℝ)) := (one_div _).symm
  have hba_ge : 64 * (n : ℝ) ^ 2 ≤ b / a := by
    have hmin_ge_L : L ≤ min ((B : ℝ) / 2) (((B : ℝ) / 2) ^ (d - 1 - 1) * (2 * (B : ℝ) * ε)) := by
      refine le_min (by linarith) ?_
      have hpow_ge : L / (2 * ε) ≤ ((B : ℝ) / 2) ^ (d - 1) := by
        have h1 : (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (B : ℝ) / 2 := by linarith
        have h2 := Real.rpow_le_rpow (by positivity) h1 (Nat.cast_nonneg (d - 1))
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd1_pos.ne', Real.rpow_one,
          Real.rpow_natCast] at h2
        exact h2
      have hsub : d - 1 = (d - 1 - 1) + 1 := by omega
      have hpow_split : ((B : ℝ) / 2) ^ (d - 1) = ((B : ℝ) / 2) ^ (d - 1 - 1) * ((B : ℝ) / 2) := by
        rw [← pow_succ, ← hsub]
      have heq : ((B : ℝ) / 2) ^ (d - 1 - 1) * (2 * (B : ℝ) * ε) =
          4 * ((B : ℝ) / 2) ^ (d - 1) * ε := by
        rw [hpow_split]; ring
      rw [heq]
      have hmul : 4 * (L / (2 * ε)) * ε ≤ 4 * ((B : ℝ) / 2) ^ (d - 1) * ε := by
        nlinarith [hε_pos]
      have hsimp : 4 * (L / (2 * ε)) * ε = 2 * L := by field_simp; ring
      linarith
    exact hexp_L.trans ((Real.exp_le_exp.2 hmin_ge_L).trans hratP)
  -- Final layer `d` (`AND` of `w_d = ⌊1 / (4 * n * a)⌋` copies).
  let wd : ℕ := Nat.floor (1 / (4 * (n : ℝ) * a))
  have h4na_le : 4 * (n : ℝ) * a ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left ha_le_8n (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ))
    have hsimp : 4 * (n : ℝ) * (1 / (8 * (n : ℝ))) = 1 / 2 := by field_simp; ring
    linarith
  have hinv_ge2 : (2 : ℝ) ≤ 1 / (4 * (n : ℝ) * a) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hwd_le : (wd : ℝ) ≤ 1 / (4 * (n : ℝ) * a) := Nat.floor_le (by positivity)
  have hwd_ge : 1 / (8 * (n : ℝ) * a) ≤ (wd : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (4 * (n : ℝ) * a))
    have hhalf : 1 / (8 * (n : ℝ) * a) = (1 / (4 * (n : ℝ) * a)) / 2 := by field_simp; ring
    rw [hhalf]; linarith
  have hwd_exp : (wd : ℝ) ≤ Real.exp (6 * (B : ℝ)) := by
    have hinv_a : 1 / a ≤ Real.exp (6 * (B : ℝ)) := by
      rw [div_le_iff₀ ha_pos]
      have := mul_le_mul_of_nonneg_left huP_lo (Real.exp_pos (6 * (B : ℝ))).le
      rw [← Real.exp_add, show 6 * (B : ℝ) + -6 * (B : ℝ) = 0 by ring, Real.exp_zero] at this
      linarith
    have h1 : 1 / (4 * (n : ℝ) * a) ≤ 1 / a := by
      refine div_le_div_of_nonneg_left zero_le_one ha_pos ?_
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
    exact hwd_le.trans (h1.trans hinv_a)
  -- Assemble the full depth-`d` fan-in schedule and compile every tree in `TreeSpace`.
  let fanin : Fin d → ℕ := fun s =>
    if h : s.val < d - 1 then faninPrev ⟨s.val, h⟩ else wd
  have hdeq : d = (d - 1) + 1 := by omega
  let faninS : Fin ((d - 1) + 1) → ℕ := Fin.snoc faninPrev wd
  have hfanS_init : (fun s : Fin (d - 1) => faninS s.castSucc) = faninPrev := by
    funext s; simp [faninS]
  have hfanS_last : faninS (Fin.last (d - 1)) = wd := by simp [faninS]
  let Ω := TreeSpace n ((d - 1) + 1) faninS
  let : Fintype Ω := instFintypeTreeSpace n ((d - 1) + 1) faninS
  have : Nonempty Ω := nonempty_treeSpace hn ((d - 1) + 1) faninS
  -- Compile every `ω : Ω` using `compile_treeSpace`.
  have hcomp : ∀ ω : Ω,
      ∃ (gBase : ℕ) (base : Program Unbounded.extSignature n gBase)
        (andLine : Line Unbounded.extSignature n gBase),
        (∃ ar, andLine.op = .ac (.and ar)) ∧
        gBase + 1 ≤ treeSizeBound n ((d - 1) + 1) faninS ∧
        (Program.gate base andLine).wireDepthsWith extGateCost (.gate (Fin.last gBase)) ≤ d ∧
        ∀ (extra : (m : ℕ) → BooleanFunction m) (x : BitString n),
          (Program.gate base andLine).trace (Unbounded.extInterpretation extra) x
            (.gate (Fin.last gBase)) =
          evalTreeSpace (recenteredLeafMap hn i j) true faninS ω x := by
    intro ω
    obtain ⟨gB, b, rl, hand, _, hsz, hdep, hev⟩ :=
      compile_treeSpace hn (recenteredLeafMap hn i j) ((d - 1) + 1) (by omega) true faninS ω
    exact ⟨gB, b, rl, hand rfl, hsz, hdep.trans (by omega), hev⟩
  choose gBase base andLine hand hsz hdep hev using hcomp
  -- Upper bound `treeSizeBound n ((d - 1) + 1) faninS` in terms of `B` and `n`.
  have htree_le : (treeSizeBound n ((d - 1) + 1) faninS : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * Real.exp (((d - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2)) := by
    have hgen : ∀ (r : ℕ) (hr : 1 ≤ r) (f : Fin r → ℕ),
        (∀ s : Fin r, (f s : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1)) →
        (treeSizeBound n r f : ℝ) ≤
          ((n + 1 : ℕ) : ℝ) * Real.exp (((r - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2)) := by
      intro r hr f hf
      induction r with
      | zero => omega
      | succ r ih =>
        cases r with
        | zero => simp
        | succ r =>
          have hprev := ih (by omega) (fun s => f s.castSucc) (fun s => hf s.castSucc)
          simp only [Nat.add_sub_cancel] at hprev
          simp only [treeSizeBound_succ_succ, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
            Nat.add_sub_cancel]
          have hfl := hf (Fin.last (r + 1))
          have h1e : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) *
              Real.exp ((r : ℝ) * (7 * (B : ℝ) + 2)) :=
            one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ n + 1 by omega))
              (Real.one_le_exp (by positivity))
          have hadd1 : (f (Fin.last (r + 1)) : ℝ) + 1 ≤ Real.exp (7 * (B : ℝ) + 2) := by
            have h2e : (1 : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1) := Real.one_le_exp (by positivity)
            have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (f (Fin.last (r + 1)) : ℝ) + 1
                ≤ Real.exp (7 * (B : ℝ) + 1) + Real.exp (7 * (B : ℝ) + 1) := by linarith
              _ = 2 * Real.exp (7 * (B : ℝ) + 1) := by ring
              _ ≤ Real.exp 1 * Real.exp (7 * (B : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right he2 (Real.exp_pos _).le
              _ = Real.exp (7 * (B : ℝ) + 2) := by rw [← Real.exp_add]; congr 1; ring
          calc (1 : ℝ) + (f (Fin.last (r + 1)) : ℝ) *
                (treeSizeBound n (r + 1) (fun s => f s.castSucc) : ℝ)
              ≤ ((n + 1 : ℕ) : ℝ) * Real.exp ((r : ℝ) * (7 * (B : ℝ) + 2)) +
                (f (Fin.last (r + 1)) : ℝ) *
                  (((n + 1 : ℕ) : ℝ) * Real.exp ((r : ℝ) * (7 * (B : ℝ) + 2))) := by
                have hmul := mul_le_mul_of_nonneg_left hprev
                  (Nat.cast_nonneg (f (Fin.last (r + 1))))
                linarith
            _ = ((f (Fin.last (r + 1)) : ℝ) + 1) *
                (((n + 1 : ℕ) : ℝ) * Real.exp ((r : ℝ) * (7 * (B : ℝ) + 2))) := by ring
            _ ≤ Real.exp (7 * (B : ℝ) + 2) *
                (((n + 1 : ℕ) : ℝ) * Real.exp ((r : ℝ) * (7 * (B : ℝ) + 2))) :=
                mul_le_mul_of_nonneg_right hadd1 (by positivity)
            _ = ((n + 1 : ℕ) : ℝ) * Real.exp ((((r + 1 : ℕ) : ℝ)) * (7 * (B : ℝ) + 2)) := by
                rw [mul_left_comm, ← Real.exp_add]; congr 2; push_cast; ring
            _ = ((n : ℝ) + 1) * Real.exp (((r : ℝ) + 1) * (7 * (B : ℝ) + 2)) := by
                push_cast; rfl
    have hfanS_le : ∀ s : Fin ((d - 1) + 1), (faninS s : ℝ) ≤ Real.exp (7 * (B : ℝ) + 1) := by
      intro s
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · rw [hfanS_last]
        exact hwd_exp.trans (Real.exp_le_exp.2 (by linarith))
      · rw [show faninS s'.castSucc = faninPrev s' from Fin.snoc_castSucc _ _ _]
        exact hfanP s'
    simpa [Nat.add_sub_cancel] using hgen ((d - 1) + 1) (by omega) faninS hfanS_le
  -- Bound `(B : ℝ)` in terms of `((n / Δ) * log(n + 2)) ^ (1 / (d - 1)) + log(n + 2)`.
  let R : ℝ := ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) ^ (1 / ((d - 1 : ℕ) : ℝ))
  have hR_nn : 0 ≤ R := Real.rpow_nonneg (by positivity) _
  have hB_upper : (B : ℝ) ≤ 32 * (R + Real.log ((n + 2 : ℕ) : ℝ)) := by
    have hB_le : (B : ℝ) ≤ B_real + 2 := by
      have hBreal_nn : 0 ≤ B_real := le_trans (by positivity) (le_max_left _ _)
      have h1 : (Nat.ceil B_real : ℝ) < B_real + 1 := Nat.ceil_lt_add_one hBreal_nn
      rcases le_total 2 (Nat.ceil B_real) with h | h
      · rw [show B = Nat.ceil B_real from max_eq_right h]; linarith
      · rw [show B = 2 from max_eq_left h]; push_cast; linarith
    have h2L_le : 2 * L + 2 ≤ 32 * Real.log ((n + 2 : ℕ) : ℝ) := by
      dsimp only [L]; linarith
    have hrpow_le : 2 * (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ 32 * R := by
      have hL_le : L ≤ 8 * Real.log ((n + 2 : ℕ) : ℝ) := by dsimp only [L]; linarith
      have hL2e : L / (2 * ε) ≤ 16 * ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := by
        have hsimp : L / (2 * ε) = 2 * (n : ℝ) / (Δ : ℝ) * L := by
          dsimp only [ε]; field_simp; ring
        rw [hsimp]
        have hpos : 0 ≤ 2 * (n : ℝ) / (Δ : ℝ) := by positivity
        calc 2 * (n : ℝ) / (Δ : ℝ) * L
            ≤ 2 * (n : ℝ) / (Δ : ℝ) * (8 * Real.log ((n + 2 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hL_le hpos
          _ = 16 * ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ)) := by ring
      have h16 : (16 : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ 16 := by
        calc (16 : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ (16 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ d - 1 by omega)) hd1_pos.le)
          _ = 16 := Real.rpow_one 16
      have hr : (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) ≤ 16 * R := by
        calc (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ))
            ≤ (16 * ((n : ℝ) / (Δ : ℝ) * Real.log ((n + 2 : ℕ) : ℝ))) ^
                (1 / ((d - 1 : ℕ) : ℝ)) :=
              Real.rpow_le_rpow (by positivity) hL2e (by positivity)
          _ = (16 : ℝ) ^ (1 / ((d - 1 : ℕ) : ℝ)) * R :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 16 * R := mul_le_mul_of_nonneg_right h16 hR_nn
      linarith
    have hmax : B_real ≤ 2 * L + 2 * (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by
      have hnn1 : 0 ≤ 2 * L := by positivity
      have hnn2 : 0 ≤ 2 * (L / (2 * ε)) ^ (1 / ((d - 1 : ℕ) : ℝ)) := by positivity
      exact max_le (by linarith) (by linarith)
    linarith
  refine ⟨Ω, inferInstance, inferInstance, gBase, base, andLine, hand, ?_, hdep, ?_, ?_⟩
  · -- Size bound
    intro ω
    have hn1_exp : ((n + 1 : ℕ) : ℝ) ≤ Real.exp (Real.log ((n + 2 : ℕ) : ℝ)) := by
      rw [Real.exp_log (by positivity)]
      exact_mod_cast (show n + 1 ≤ n + 2 by omega)
    have hsz_r : ((gBase ω + 1 : ℕ) : ℝ) ≤ (treeSizeBound n ((d - 1) + 1) faninS : ℝ) := by
      exact_mod_cast hsz ω
    refine hsz_r.trans (htree_le.trans ?_)
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (((d - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2))
        ≤ Real.exp (Real.log ((n + 2 : ℕ) : ℝ)) *
            Real.exp (((d - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hn1_exp (Real.exp_pos _).le
      _ = Real.exp (Real.log ((n + 2 : ℕ) : ℝ) + ((d - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2)) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp ((300 * (d : ℝ) + 50) * (R + Real.log ((n + 2 : ℕ) : ℝ))) := by
          refine Real.exp_le_exp.2 ?_
          have hd_le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
          have h7B : 7 * (B : ℝ) + 2 ≤ 226 * (R + Real.log ((n + 2 : ℕ) : ℝ)) := by linarith
          have hmul : ((d - 1 : ℕ) : ℝ) * (7 * (B : ℝ) + 2) ≤
              (d : ℝ) * (226 * (R + Real.log ((n + 2 : ℕ) : ℝ))) :=
            mul_le_mul hd_le h7B (by positivity) (by positivity)
          nlinarith
  · -- Weight `i` rejection bound: `1 - pi_d ≤ 1 / (4 * n)`.
    intro extra x hwx
    have heq : (fun ω : Ω =>
        (Program.gate (base ω) (andLine ω)).trace (Unbounded.extInterpretation extra) x
          (.gate (Fin.last (gBase ω)))) =
        fun ω : Ω => evalTreeSpace (recenteredLeafMap hn i j) true faninS ω x :=
      funext fun ω => hev ω extra x
    dsimp only [Ω]
    rw [heq, acceptProb_treeSpace_succ_and hn (recenteredLeafMap hn i j) faninS x, hfanS_last]
    have hprev : acceptProb (TreeSpace n (d - 1) (fun s => faninS s.castSucc))
        (fun ω => evalTreeSpace (recenteredLeafMap hn i j) false (fun s => faninS s.castSucc) ω x) =
        piP := by rw [hfanS_init]; exact hpiP x hwx
    rw [hprev]
    have h1 : 1 - (wd : ℝ) * a ≤ (1 - a) ^ wd :=
      one_sub_mul_le_one_sub_pow ha_pos.le (by dsimp only [a]; linarith) wd
    have h2 : (wd : ℝ) * a ≤ 1 / (4 * (n : ℝ)) := by
      calc (wd : ℝ) * a ≤ (1 / (4 * (n : ℝ) * a)) * a := mul_le_mul_of_nonneg_right hwd_le ha_pos.le
        _ = 1 / (4 * (n : ℝ)) := by field_simp
    have hpi_eq : piP = 1 - a := by dsimp only [a]; ring
    rw [hpi_eq]; linarith only [h1, h2]
  · -- Weight `j` acceptance bound: `pj_d ≤ exp(-7 * n)`.
    intro extra x hwx
    have heq : (fun ω : Ω =>
        (Program.gate (base ω) (andLine ω)).trace (Unbounded.extInterpretation extra) x
          (.gate (Fin.last (gBase ω)))) =
        fun ω : Ω => evalTreeSpace (recenteredLeafMap hn i j) true faninS ω x :=
      funext fun ω => hev ω extra x
    dsimp only [Ω]
    rw [heq, acceptProb_treeSpace_succ_and hn (recenteredLeafMap hn i j) faninS x, hfanS_last]
    have hprev : acceptProb (TreeSpace n (d - 1) (fun s => faninS s.castSucc))
        (fun ω => evalTreeSpace (recenteredLeafMap hn i j) false (fun s => faninS s.castSucc) ω x) =
        pjP := by rw [hfanS_init]; exact hpjP x hwx
    rw [hprev]
    have hpj_eq : pjP = 1 - b := by dsimp only [b]; ring
    rw [hpj_eq]
    have h1 : (1 - b) ^ wd ≤ Real.exp (-((wd : ℝ) * b)) := by
      have hle : 1 - b ≤ Real.exp (-b) := by linarith only [Real.add_one_le_exp (-b)]
      have h0b : 0 ≤ 1 - b := by dsimp only [b]; linarith only [hpjP0]
      calc (1 - b) ^ wd ≤ (Real.exp (-b)) ^ wd := pow_le_pow_left₀ h0b hle wd
        _ = Real.exp (-((wd : ℝ) * b)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    refine h1.trans (Real.exp_le_exp.2 ?_)
    have hwdb : 8 * (n : ℝ) ≤ (wd : ℝ) * b := by
      calc 8 * (n : ℝ) = (64 * (n : ℝ) ^ 2) / (8 * (n : ℝ)) := by field_simp; ring
        _ ≤ (b / a) / (8 * (n : ℝ)) := div_le_div_of_nonneg_right hba_ge (by positivity)
        _ = (1 / (8 * (n : ℝ) * a)) * b := by field_simp
        _ ≤ (wd : ℝ) * b := mul_le_mul_of_nonneg_right hwd_ge hb_pos.le
    linarith only [hwdb, hn_pos]

/-! ### Part 8: Probabilistic Assembly of Depth-`d` `AC⁰[m]` Circuits for Symmetric Functions -/

/-- Section 4 probabilistic assembly (`OR`-rooted): given any `n ≥ 1`, `d ≥ 3`, symmetric
`f : BitString n → Bool`, modulus `m`, and for every distinct pair of weights `i ≠ j` a finite
nonempty distribution of depth-`(d - 1)` `AND`-rooted `AC⁰[m]` circuits of size `≤ S` accepting
weight `i` with probability `≥ 1 - 1 / (4 * n)` and accepting weight `j` with probability
`≤ exp(-7 * n)`, there exists a **deterministic** `OR`-rooted `AC⁰[m]` circuit of
`extGateCost`-depth `≤ d` and size `≤ 2 * n * (n + 1) ^ 2 * S + 2 * n * (n + 1) + 1` computing `f`
on all `x : BitString n`. -/
public theorem exists_combined_symmetric_circuit_orRoot {n d m S : ℕ} (hn : 1 ≤ n) (hd3 : 3 ≤ d)
    (f : BitString n → Bool) (hf : BooleanFunction.IsSymmetric f)
    (hsep : ∀ (i j : Fin (n + 1)), i ≠ j →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
        (gBase : Ω → ℕ)
        (base : (ω : Ω) → Program Unbounded.extSignature n (gBase ω))
        (andLine : (ω : Ω) → Line Unbounded.extSignature n (gBase ω)),
        (∀ ω, ∃ ar, (andLine ω).op = .ac (.and ar)) ∧
        (∀ ω, gBase ω + 1 ≤ S) ∧
        (∀ ω, (Program.gate (base ω) (andLine ω)).wireDepthsWith extGateCost
          (.gate (Fin.last (gBase ω))) ≤ d - 1) ∧
        (∀ x : BitString n, BitString.weight x = i.val →
          1 - acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace
              (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last (gBase ω)))) ≤
            1 / (4 * (n : ℝ))) ∧
        (∀ x : BitString n, BitString.weight x = j.val →
          acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace
              (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last (gBase ω)))) ≤
            Real.exp (-7 * (n : ℝ)))) :
    ∃ (gMid : ℕ) (Pmid : Program Unbounded.extSignature n gMid)
      (topOrLine : Line Unbounded.extSignature n gMid),
      (∃ ar, topOrLine.op = .ac (.or ar)) ∧
      gMid + 1 ≤ 2 * n * (n + 1) ^ 2 * S + 2 * n * (n + 1) + 1 ∧
      (Program.gate Pmid topOrLine).wireDepthsWith extGateCost (.gate (Fin.last gMid)) ≤ d ∧
      ∀ x : BitString n,
        (Program.gate Pmid topOrLine).trace (Unbounded.extInterpretation (modGate m)) x
          (.gate (Fin.last gMid)) = f x := by
  let interp := Unbounded.extInterpretation (modGate m)
  -- Companion function `g : Fin (n + 1) → Bool`.
  let gFun : Fin (n + 1) → Bool := fun w => f (fun k : Fin n => decide (k.val < w.val))
  have hfg : ∀ x : BitString n, f x = gFun ⟨BitString.weight x, Nat.lt_succ_of_le (by
      simpa using BitString.weight_le x)⟩ := by
    intro x
    let y : BitString n := fun k => decide (k.val < BitString.weight x)
    have hwy : BitString.weight y = BitString.weight x := by
      simp only [BitString.weight, y]
      have hcard : #(Finset.univ.filter fun k : Fin n => k.val < BitString.weight x) =
          BitString.weight x := by
        have hle : BitString.weight x ≤ n := by simpa using BitString.weight_le x
        let e : Fin (BitString.weight x) ↪ Fin n :=
          ⟨fun t => ⟨t.val, lt_of_lt_of_le t.isLt hle⟩,
            fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have himg : (Finset.univ : Finset (Fin (BitString.weight x))).map e =
            Finset.univ.filter fun k : Fin n => k.val < BitString.weight x := by
          ext k; simp only [mem_map, mem_univ, true_and, mem_filter, e]
          constructor
          · rintro ⟨t, rfl⟩; exact t.isLt
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
        rw [← himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact hcard
    exact hf x y hwy.symm
  -- Choose the separator distribution for every distinct pair `(i, j)`.
  let Pair := {p : Fin (n + 1) × Fin (n + 1) // p.1 ≠ p.2}
  choose Ωp hFinP hNeP gBaseP baseP andLineP handP hszP hdepP haccP hrejP using
    fun p : Pair => hsep p.1.1 p.1.2 p.2
  -- Product space for a single round `t` over all pairs `p : Pair`, then `2 * n` independent
  -- rounds.
  let RoundSpace := ∀ p : Pair, Ωp p
  let : ∀ p : Pair, Fintype (Ωp p) := hFinP
  have : ∀ p : Pair, Nonempty (Ωp p) := hNeP
  let FullSpace := Fin (2 * n) → RoundSpace
  let validI : Finset (Fin (n + 1)) := Finset.univ.filter fun i => gFun i = true
  -- Evaluate the candidate randomized circuit on sample `ω : FullSpace` and input `x`.
  let evalPair (p : Pair) (u : Ωp p) (x : BitString n) : Bool :=
    (Program.gate (baseP p u) (andLineP p u)).trace interp x (.gate (Fin.last (gBaseP p u)))
  let evalClause (i : Fin (n + 1)) (r : RoundSpace) (x : BitString n) : Bool :=
    decide (∀ (j : Fin (n + 1)) (h : i ≠ j), evalPair ⟨(i, j), h⟩ (r ⟨(i, j), h⟩) x = true)
  let evalFull (ω : FullSpace) (x : BitString n) : Bool :=
    decide (∃ i ∈ validI, ∃ t : Fin (2 * n), evalClause i (ω t) x = true)
  -- Show per-input error probability is strictly `< 2 ^ (-(n + 1))`, so sum over `2^n` inputs `<
  -- 1`.
  have herr_lt : ∀ x : BitString n,
      acceptProb FullSpace (fun ω => decide (evalFull ω x ≠ f x)) < (2 : ℝ)⁻¹ ^ (n + 1) := by
    intro x
    let w : Fin (n + 1) := ⟨BitString.weight x, Nat.lt_succ_of_le (by
      simpa using BitString.weight_le x)⟩
    have hfx : f x = gFun w := hfg x
    by_cases hgw : gFun w = true
    · -- `f x = true`: error implies `evalClause w (ω t) x = false` for all `t : Fin (2 * n)`.
      have hw_mem : w ∈ validI := mem_filter.2 ⟨mem_univ w, hgw⟩
      have hmono : acceptProb FullSpace (fun ω => decide (evalFull ω x ≠ f x)) ≤
          acceptProb (Fin (2 * n) → RoundSpace)
            (fun ω => decide (∀ t : Fin (2 * n), (!evalClause w (ω t) x) = true)) := by
        refine acceptProb_mono fun ω hω => ?_
        simp only [decide_eq_true_eq, hfx, hgw, ne_eq, evalFull] at hω
        simp only [decide_eq_true_eq, Bool.not_eq_true']
        intro t
        cases hc : evalClause w (ω t) x
        · rfl
        · exfalso
          apply hω
          exact ⟨w, hw_mem, t, hc⟩
      rw [acceptProb_pi_all (w := 2 * n) (p := fun r : RoundSpace => !evalClause w r x)] at hmono
      -- Single-round rejection probability for `w` is `≤ n * (1 / (4 * n)) = 1 / 4`.
      have hround : acceptProb RoundSpace (fun r => !evalClause w r x) ≤ 1 / 4 := by
        let Jset := {j : Fin (n + 1) // w ≠ j}
        have hJcard : Fintype.card Jset = n := by
          have : Fintype.card Jset = #(Finset.univ.erase w) := by
            rw [Fintype.card_subtype]
            congr 1; ext j; simp [ne_comm]
          rw [this, Finset.card_erase_of_mem (mem_univ w), Finset.card_univ, Fintype.card_fin]
          omega
        have hm2 : acceptProb RoundSpace (fun r => !evalClause w r x) ≤
            acceptProb RoundSpace (fun r => decide (∃ j : Jset,
              (!evalPair ⟨(w, j.1), j.2⟩ (r ⟨(w, j.1), j.2⟩) x) = true)) := by
          refine acceptProb_mono fun r hr => ?_
          simp only [evalClause, Bool.not_eq_true', decide_eq_false_iff_not, not_forall] at hr
          obtain ⟨j, hne, hj⟩ := hr
          simp only [decide_eq_true_eq]
          exact ⟨⟨j, hne⟩, by cases h : evalPair ⟨(w, j), hne⟩ (r ⟨(w, j), hne⟩) x <;> simp_all⟩
        refine hm2.trans ((acceptProb_exists_le_sum _).trans ?_)
        have hterm : ∀ j : Jset,
            acceptProb RoundSpace (fun r => !evalPair ⟨(w, j.1), j.2⟩ (r ⟨(w, j.1), j.2⟩) x) ≤
              1 / (4 * (n : ℝ)) := by
          intro j
          change acceptProb (∀ p : Pair, Ωp p)
            (fun r => !evalPair ⟨(w, j.1), j.2⟩ (r ⟨(w, j.1), j.2⟩) x) ≤ _
          rw [acceptProb_comp_proj (α := Pair) (Ω := Ωp) (a0 := ⟨(w, j.1), j.2⟩)
            (p := fun u => !evalPair ⟨(w, j.1), j.2⟩ u x), ← one_sub_acceptProb]
          exact haccP ⟨(w, j.1), j.2⟩ x rfl
        calc ∑ j : Jset, acceptProb RoundSpace
              (fun r => !evalPair ⟨(w, j.1), j.2⟩ (r ⟨(w, j.1), j.2⟩) x)
            ≤ ∑ _j : Jset, (1 / (4 * (n : ℝ))) := Finset.sum_le_sum fun j _ => hterm j
          _ = (n : ℝ) * (1 / (4 * (n : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, hJcard, nsmul_eq_mul]
          _ = 1 / 4 := by
              have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 (by omega)).ne'
              field_simp
      refine hmono.trans_lt ?_
      have h1 : (acceptProb RoundSpace (fun r => !evalClause w r x)) ^ (2 * n) ≤
          (1 / 4 : ℝ) ^ (2 * n) :=
        pow_le_pow_left₀ (acceptProb_nonneg _) hround (2 * n)
      refine h1.trans_lt ?_
      have h4 : (1 / 4 : ℝ) ^ (2 * n) = (2 : ℝ)⁻¹ ^ (4 * n) := by
        rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul]
        congr 1; ring
      rw [h4]
      exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega : n + 1 < 4 * n)
    · -- `f x = false`: error implies `∃ i ∈ validI, ∃ t, evalClause i (ω t) x = true`.
      have hgw_f : gFun w = false := Bool.eq_false_iff.2 hgw
      have hmono : acceptProb FullSpace (fun ω => decide (evalFull ω x ≠ f x)) ≤
          acceptProb FullSpace (fun ω =>
            decide (∃ p : {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n),
              evalClause p.1.1 (ω p.2) x = true)) := by
        refine acceptProb_mono fun ω hω => ?_
        simp only [decide_eq_true_eq, hfx, hgw_f, ne_eq, Bool.not_eq_false, evalFull] at hω
        obtain ⟨i, hi, t, ht⟩ := hω
        exact decide_eq_true ⟨(⟨i, hi⟩, t), ht⟩
      refine (hmono.trans (acceptProb_exists_le_sum _)).trans_lt ?_
      have hterm : ∀ p : {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n),
          acceptProb FullSpace (fun ω => evalClause p.1.1 (ω p.2) x) ≤ Real.exp (-7 * (n : ℝ)) := by
        intro ⟨⟨i, hi⟩, t⟩
        have hne : i ≠ w := by
          intro heq; subst heq
          have := (mem_filter.1 hi).2; simp [hgw_f] at this
        have h1 : acceptProb FullSpace (fun ω => evalClause i (ω t) x) ≤
            acceptProb FullSpace (fun ω => evalPair ⟨(i, w), hne⟩ (ω t ⟨(i, w), hne⟩) x) := by
          refine acceptProb_mono fun ω hω => ?_
          simp only [evalClause, decide_eq_true_eq] at hω
          exact hω w hne
        refine h1.trans ?_
        change acceptProb (∀ _ : Fin (2 * n), RoundSpace)
          (fun ω => evalPair ⟨(i, w), hne⟩ (ω t ⟨(i, w), hne⟩) x) ≤ _
        rw [acceptProb_comp_proj (Ω := fun _ : Fin (2 * n) => RoundSpace) (a0 := t)
          (p := fun r : RoundSpace => evalPair ⟨(i, w), hne⟩ (r ⟨(i, w), hne⟩) x)]
        change acceptProb (∀ p : Pair, Ωp p)
          (fun r => evalPair ⟨(i, w), hne⟩ (r ⟨(i, w), hne⟩) x) ≤ _
        rw [acceptProb_comp_proj (α := Pair) (Ω := Ωp) (a0 := ⟨(i, w), hne⟩)
          (p := fun u => evalPair ⟨(i, w), hne⟩ u x)]
        exact hrejP ⟨(i, w), hne⟩ x rfl
      have hsum_le : ∑ p : {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n),
            acceptProb FullSpace (fun ω => evalClause p.1.1 (ω p.2) x) ≤
          ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) * Real.exp (-7 * (n : ℝ)) := by
        calc ∑ p : {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n), _
            ≤ ∑ _p : {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n), Real.exp (-7 * (n : ℝ)) :=
              Finset.sum_le_sum fun p _ => hterm p
          _ = (#validI : ℝ) * ((2 * n : ℕ) : ℝ) * Real.exp (-7 * (n : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_coe,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
          _ ≤ ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) * Real.exp (-7 * (n : ℝ)) := by
              have hcard : #validI ≤ n + 1 :=
                (Finset.card_le_univ _).trans_eq (by simp)
              gcongr
      refine hsum_le.trans_lt ?_
      -- Show `(n + 1) * (2 * n) * exp(-7 * n) < (2⁻¹) ^ (n + 1)` for all `n ≥ 1`.
      have h2_lt_e : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2pow : (2 : ℝ) ^ (n + 1) ≤ Real.exp (2 * (n : ℝ)) := by
        calc (2 : ℝ) ^ (n + 1) ≤ (Real.exp 1) ^ (n + 1) :=
              pow_le_pow_left₀ (by norm_num) h2_lt_e.le (n + 1)
          _ = Real.exp ((n + 1 : ℕ) : ℝ) := by rw [← Real.exp_nat_mul]; simp
          _ ≤ Real.exp (2 * (n : ℝ)) := Real.exp_le_exp.2 (by
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
              push_cast; linarith)
      have hpoly : ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) < Real.exp (5 * (n : ℝ)) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have h1 : (n : ℝ) + 1 ≤ Real.exp (n : ℝ) := by linarith [Real.add_one_le_exp (n : ℝ)]
        have h2 : 2 * (n : ℝ) ≤ Real.exp (2 * (n : ℝ)) := by
          linarith [Real.add_one_le_exp (2 * (n : ℝ))]
        have hlt_exp : Real.exp (3 * (n : ℝ)) < Real.exp (5 * (n : ℝ)) :=
          Real.exp_lt_exp.2 (by linarith)
        calc ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ)
            = ((n : ℝ) + 1) * (2 * (n : ℝ)) := by push_cast; ring
          _ ≤ Real.exp (n : ℝ) * Real.exp (2 * (n : ℝ)) :=
              mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
          _ = Real.exp (3 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ < Real.exp (5 * (n : ℝ)) := hlt_exp
      rw [inv_pow, inv_eq_one_div, lt_div_iff₀ (by positivity)]
      calc ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) * Real.exp (-7 * (n : ℝ)) * (2 : ℝ) ^ (n + 1)
          < Real.exp (5 * (n : ℝ)) * Real.exp (-7 * (n : ℝ)) * (2 : ℝ) ^ (n + 1) := by
            have hmul1 : ((n + 1 : ℕ) : ℝ) * ((2 * n : ℕ) : ℝ) * Real.exp (-7 * (n : ℝ)) <
                Real.exp (5 * (n : ℝ)) * Real.exp (-7 * (n : ℝ)) :=
              mul_lt_mul_of_pos_right hpoly (Real.exp_pos _)
            exact mul_lt_mul_of_pos_right hmul1 (by positivity)
        _ ≤ Real.exp (5 * (n : ℝ)) * Real.exp (-7 * (n : ℝ)) * Real.exp (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2pow (by positivity)
        _ = 1 := by
            rw [← Real.exp_add, ← Real.exp_add,
              show 5 * (n : ℝ) + -7 * (n : ℝ) + 2 * (n : ℝ) = 0 by ring, Real.exp_zero]
  -- Sum over all `2 ^ n` inputs is `< 2 ^ n * 2 ^ (-(n + 1)) = 1 / 2 < 1`.
  have hsum_lt : ∑ x : BitString n, acceptProb FullSpace (fun ω => decide (evalFull ω x ≠
    f x)) < 1 := by
    calc ∑ x : BitString n, acceptProb FullSpace (fun ω => decide (evalFull ω x ≠ f x))
        < ∑ _x : BitString n, (2 : ℝ)⁻¹ ^ (n + 1) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => herr_lt x
      _ = (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (n + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
      _ < 1 := by norm_num
  -- Extract a deterministic sample `ω0 : FullSpace` with zero error on all inputs!
  obtain ⟨ω0, hω0⟩ := exists_zero_error_of_sum_acceptProb_lt_one _ hsum_lt
  have hω0_eq : ∀ x : BitString n, evalFull ω0 x = f x := fun x => by
    have h := hω0 x
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at h
    exact h
  -- Compile `ω0` into a single `AC⁰[m]` circuit by collapsing the root `AND` gates of `andLineP`
  -- into each clause's `AND` gate, then taking a single top `OR` gate!
  let ClauseKey := {i : Fin (n + 1) // i ∈ validI} × Fin (2 * n)
  let LeafKey (ck : ClauseKey) := {j : Fin (n + 1) // ck.1.1 ≠ j}
  -- Concatenate all `baseP` programs across `(ck, lk)` (WITHOUT adding `andLineP`!).
  let AllKey := Σ ck : ClauseKey, LeafKey ck
  let gk (k : AllKey) : ℕ := gBaseP ⟨(k.1.1.1, k.2.1), k.2.2⟩ (ω0 k.1.2 ⟨(k.1.1.1, k.2.1), k.2.2⟩)
  let Pk (k : AllKey) : Program Unbounded.extSignature n (gk k) :=
    baseP ⟨(k.1.1.1, k.2.1), k.2.2⟩ (ω0 k.1.2 ⟨(k.1.1.1, k.2.1), k.2.2⟩)
  let eAll : Fin (Fintype.card AllKey) ≃ AllKey := (Fintype.equivFinOfCardEq rfl).symm
  obtain ⟨Pbase, embFin, hbase_trFin, hbase_depFin⟩ :=
    exists_concatExtPrograms (fun idx => gk (eAll idx)) (fun idx => Pk (eAll idx))
  let gBaseTot : ℕ := ∑ idx : Fin (Fintype.card AllKey), gk (eAll idx)
  let emb (k : AllKey) (w : Wire n (gk k)) : Wire n gBaseTot :=
    embFin (eAll.symm k) (by rw [Equiv.apply_symm_apply]; exact w)
  have hbase_tr : ∀ (extra : (ar : ℕ) → BooleanFunction ar) (x : BitString n) (k : AllKey)
      (w : Wire n (gk k)),
      Pbase.trace (Unbounded.extInterpretation extra) x (emb k w) =
        (Pk k).trace (Unbounded.extInterpretation extra) x w := by
    intro extra x k w
    dsimp only [emb]
    rw [hbase_trFin]
    have hcast : ∀ (k' : AllKey) (h : k' = k) (heq : Wire n (gk k') = Wire n (gk k)),
        (Pk k').trace (Unbounded.extInterpretation extra) x (heq.mpr w) =
          (Pk k).trace (Unbounded.extInterpretation extra) x w := by
      rintro _ rfl _; rfl
    exact hcast _ (Equiv.apply_symm_apply eAll k) _
  have hbase_dep : ∀ (k : AllKey) (w : Wire n (gk k)),
      Pbase.wireDepthsWith extGateCost (emb k w) = (Pk k).wireDepthsWith extGateCost w := by
    intro k w
    dsimp only [emb]
    rw [hbase_depFin]
    have hcast : ∀ (k' : AllKey) (h : k' = k) (heq : Wire n (gk k') = Wire n (gk k)),
        (Pk k').wireDepthsWith extGateCost (heq.mpr w) =
          (Pk k).wireDepthsWith extGateCost w := by
      rintro _ rfl _; rfl
    exact hcast _ (Equiv.apply_symm_apply eAll k) _
  -- For each clause `ck`, merge all `andLineP` inputs for `lk : LeafKey ck` into ONE `AND` gate!
  let clauseWireIdx (ck : ClauseKey) :=
    Σ lk : LeafKey ck, Fin (Unbounded.extSignature.Arity
      (andLineP ⟨(ck.1.1, lk.1), lk.2⟩ (ω0 ck.2 ⟨(ck.1.1, lk.1), lk.2⟩)).op)
  let clauseEquiv (ck : ClauseKey) :
      Fin (Fintype.card (clauseWireIdx ck)) ≃ clauseWireIdx ck :=
    (Fintype.equivFinOfCardEq rfl).symm
  let clauseLine (ck : ClauseKey) : Line Unbounded.extSignature n gBaseTot :=
    let ar := Fintype.card (clauseWireIdx ck)
    ⟨.ac (.and ar), fun a =>
      emb ⟨ck, (clauseEquiv ck a).1⟩
        ((andLineP ⟨(ck.1.1, (clauseEquiv ck a).1.1), (clauseEquiv ck a).1.2⟩
          (ω0 ck.2 ⟨(ck.1.1, (clauseEquiv ck a).1.1), (clauseEquiv ck a).1.2⟩)).wires
            (clauseEquiv ck a).2)⟩
  let gClauses := Fintype.card ClauseKey
  let eCl : Fin gClauses ≃ ClauseKey := (Fintype.equivFinOfCardEq rfl).symm
  let Pmid : Program Unbounded.extSignature n (gBaseTot + gClauses) :=
    addExtLayer Pbase (fun idx => clauseLine (eCl idx)) gClauses le_rfl
  let topOrLine : Line Unbounded.extSignature n (gBaseTot + gClauses) :=
    ⟨.ac (.or gClauses), fun idx => Wire.gate (Fin.natAdd gBaseTot idx)⟩
  refine ⟨gBaseTot + gClauses, Pmid, topOrLine, ⟨gClauses, rfl⟩, ?_, ?_, fun x => ?_⟩
  · -- Size bound: `gBaseTot + gClauses + 1 ≤ 2 * n * (n + 1) ^ 2 * S + 2 * n * (n + 1) + 1`.
    have hgCl_le : gClauses ≤ 2 * n * (n + 1) := by
      dsimp only [gClauses, ClauseKey]
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      have hcard : #validI ≤ n + 1 :=
        (Finset.card_le_univ _).trans_eq (by simp)
      nlinarith
    have hgBase_le : gBaseTot ≤ 2 * n * (n + 1) ^ 2 * S := by
      have hcardAll : Fintype.card AllKey ≤ 2 * n * (n + 1) ^ 2 := by
        dsimp only [AllKey]
        rw [Fintype.card_sigma]
        calc ∑ ck : ClauseKey, Fintype.card (LeafKey ck)
            ≤ ∑ _ck : ClauseKey, (n + 1) := Finset.sum_le_sum fun ck _ => by
              calc Fintype.card (LeafKey ck) ≤ Fintype.card (Fin (n + 1)) :=
                    Fintype.card_subtype_le _
                _ = n + 1 := Fintype.card_fin _
          _ = gClauses * (n + 1) := by simp [gClauses]
          _ ≤ (2 * n * (n + 1)) * (n + 1) := Nat.mul_le_mul_right _ hgCl_le
          _ = 2 * n * (n + 1) ^ 2 := by ring
      calc gBaseTot
          ≤ ∑ _idx : Fin (Fintype.card AllKey), S := Finset.sum_le_sum fun idx _ => by
            have := hszP ⟨((eAll idx).1.1.1, (eAll idx).2.1), (eAll idx).2.2⟩
              (ω0 (eAll idx).1.2 ⟨((eAll idx).1.1.1, (eAll idx).2.1), (eAll idx).2.2⟩)
            dsimp only [gk]; omega
        _ = Fintype.card AllKey * S := by simp
        _ ≤ 2 * n * (n + 1) ^ 2 * S := Nat.mul_le_mul_right S hcardAll
    omega
  · -- Depth bound: each `andLineP` input has depth `≤ d - 2`, so each `clauseLine` has depth
    -- `≤ d - 1`, and `topOrLine` has depth `≤ d`!
    simp only [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last]
    refine (line_depthWith_le _ _ (d - 1) fun idx => ?_).trans
      (by simp [topOrLine]; omega)
    dsimp only [topOrLine, Pmid]
    rw [addExtLayer_wireDepthsWith_new Pbase (fun idx => clauseLine (eCl idx)) gClauses le_rfl idx]
    simp only [Fin.eta]
    refine (line_depthWith_le _ _ (d - 2) fun a => ?_).trans
      (by simp [clauseLine]; omega)
    dsimp only [clauseLine]
    rw [hbase_dep]
    dsimp only [Pk]
    let ck := eCl idx
    let lk := (clauseEquiv ck a).1
    let u := (clauseEquiv ck a).2
    -- Show wire `u` of `andLineP` has depth `≤ d - 2` since `andLineP` is an `AND` gate of depth
    -- `≤ d - 1`.
    let p : Pair := ⟨(ck.1.1, lk.1), lk.2⟩
    let u0 := ω0 ck.2 p
    have hdep_p := hdepP p u0
    obtain ⟨ar, har⟩ := handP p u0
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
      Line.depthWith_eq_sup] at hdep_p
    have hcost : extGateCost (andLineP p u0).op = 1 := by rw [har]; rfl
    rw [hcost] at hdep_p
    have hle_sup : (baseP p u0).wireDepthsWith extGateCost ((andLineP p u0).wires u) ≤
        Finset.univ.sup fun u' =>
          (baseP p u0).wireDepthsWith extGateCost ((andLineP p u0).wires u') :=
      Finset.le_sup
        (f := fun u' => (baseP p u0).wireDepthsWith extGateCost ((andLineP p u0).wires u'))
        (mem_univ u)
    exact le_trans hle_sup (by omega)
  · -- Correctness: `(Program.gate Pmid topOrLine).trace ... = evalFull ω0 x = f x`.
    rw [← hω0_eq x]
    simp only [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last, Line.eval,
      Unbounded.extInterpretation_ac, Unbounded.interpretation_or, topOrLine]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    dsimp only [evalFull]
    rw [decide_eq_true_iff]
    have hand_eval_iff : ∀ {gB : ℕ} (P : Program Unbounded.extSignature n gB)
        (L : Line Unbounded.extSignature n gB) {ar : ℕ} (hL : L.op = .ac (.and ar)),
        L.eval interp x (P.eval interp x) = true ↔
          ∀ u : Fin (Unbounded.extSignature.Arity L.op), P.trace interp x (L.wires u) = true := by
      rintro gB P ⟨op, wires⟩ ar rfl
      simp only [Line.eval, interp, Unbounded.extInterpretation_ac, Unbounded.interpretation_and,
        Function.comp_apply, decide_eq_true_eq]
      rfl
    have hclause_eval : ∀ idx : Fin gClauses,
        Pmid.trace interp x (.gate (Fin.natAdd gBaseTot idx)) =
          evalClause (eCl idx).1.1 (ω0 (eCl idx).2) x := by
      intro idx
      rw [addExtLayer_trace_new]
      simp only [Fin.eta, clauseLine, Line.eval, Unbounded.extInterpretation_ac,
        Unbounded.interpretation_and, Function.comp_apply, evalClause]
      rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
      let ck := eCl idx
      constructor
      · intro hall j hne
        let lk : LeafKey ck := ⟨j, hne⟩
        let p : Pair := ⟨(ck.1.1, j), hne⟩
        let u0 := ω0 ck.2 p
        obtain ⟨ar, har⟩ := handP p u0
        dsimp only [evalPair]
        rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last]
        refine (hand_eval_iff (baseP p u0) (andLineP p u0) har).2 fun u => ?_
        have h := hall ((clauseEquiv ck).symm ⟨lk, u⟩)
        have hcast : ∀ (q : clauseWireIdx ck), q = ⟨lk, u⟩ →
            Pbase.trace interp x (emb ⟨ck, q.1⟩
              ((andLineP ⟨(ck.1.1, q.1.1), q.1.2⟩
                  (ω0 ck.2 ⟨(ck.1.1, q.1.1), q.1.2⟩)).wires q.2)) =
            Pbase.trace interp x (emb ⟨ck, lk⟩ ((andLineP p u0).wires u)) := by
          rintro _ rfl; rfl
        have h' : Pbase.trace interp x (emb ⟨ck, lk⟩ ((andLineP p u0).wires u)) = true :=
          (hcast _ (Equiv.apply_symm_apply (clauseEquiv ck) ⟨lk, u⟩)).symm.trans h
        exact (hbase_tr (modGate m) x ⟨ck, lk⟩ ((andLineP p u0).wires u)).symm.trans h'
      · intro hall a
        let lk := (clauseEquiv ck a).1
        let u := (clauseEquiv ck a).2
        let p : Pair := ⟨(ck.1.1, lk.1), lk.2⟩
        let u0 := ω0 ck.2 p
        obtain ⟨ar, har⟩ := handP p u0
        have hp_true := hall lk.1 lk.2
        dsimp only [evalPair] at hp_true
        rw [Program.trace_gateWire, Program.gateFunction, Program.eval_gate_last] at hp_true
        have hwire : (baseP p u0).trace interp x ((andLineP p u0).wires u) = true :=
          (hand_eval_iff (baseP p u0) (andLineP p u0) har).1 hp_true u
        change Pbase.trace interp x (emb ⟨ck, lk⟩ ((andLineP p u0).wires u)) = true
        rw [hbase_tr (modGate m) x ⟨ck, lk⟩ ((andLineP p u0).wires u)]
        exact hwire
    constructor
    · rintro ⟨idx, hidx⟩
      change Pmid.trace interp x (.gate (Fin.natAdd gBaseTot idx)) = true at hidx
      rw [hclause_eval idx] at hidx
      exact ⟨(eCl idx).1.1, (eCl idx).1.2, (eCl idx).2, hidx⟩
    · rintro ⟨i, hi, t, ht⟩
      refine ⟨eCl.symm (⟨i, hi⟩, t), ?_⟩
      change Pmid.trace interp x (.gate (Fin.natAdd gBaseTot (eCl.symm (⟨i, hi⟩, t)))) = true
      rw [hclause_eval, Equiv.apply_symm_apply]
      exact ht

/-- Section 4 probabilistic assembly: `Circuit` wrapper around
`exists_combined_symmetric_circuit_orRoot`. -/
public theorem exists_combined_symmetric_circuit {n d m S : ℕ} (hn : 1 ≤ n) (hd3 : 3 ≤ d)
    (f : BitString n → Bool) (hf : BooleanFunction.IsSymmetric f)
    (hsep : ∀ (i j : Fin (n + 1)), i ≠ j →
      ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω)
        (gBase : Ω → ℕ)
        (base : (ω : Ω) → Program Unbounded.extSignature n (gBase ω))
        (andLine : (ω : Ω) → Line Unbounded.extSignature n (gBase ω)),
        (∀ ω, ∃ ar, (andLine ω).op = .ac (.and ar)) ∧
        (∀ ω, gBase ω + 1 ≤ S) ∧
        (∀ ω, (Program.gate (base ω) (andLine ω)).wireDepthsWith extGateCost
          (.gate (Fin.last (gBase ω))) ≤ d - 1) ∧
        (∀ x : BitString n, BitString.weight x = i.val →
          1 - acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace
              (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last (gBase ω)))) ≤
            1 / (4 * (n : ℝ))) ∧
        (∀ x : BitString n, BitString.weight x = j.val →
          acceptProb Ω (fun ω =>
            (Program.gate (base ω) (andLine ω)).trace
              (Unbounded.extInterpretation (modGate m)) x (.gate (Fin.last (gBase ω)))) ≤
            Real.exp (-7 * (n : ℝ)))) :
    ∃ C : Circuit Unbounded.extSignature n 1,
      C.size ≤ 2 * n * (n + 1) ^ 2 * S + 2 * n * (n + 1) + 1 ∧
      C.depthWith extGateCost ≤ d ∧
      C.Computes (Unbounded.extInterpretation (modGate m)) (fun x _ => f x) := by
  obtain ⟨gMid, Pmid, topOrLine, _, hsz, hdep, hev⟩ :=
    exists_combined_symmetric_circuit_orRoot hn hd3 f hf hsep
  let C : Circuit Unbounded.extSignature n 1 :=
    { size := gMid + 1, program := Program.gate Pmid topOrLine,
      outputs := fun _ => Wire.gate (Fin.last gMid) }
  refine ⟨C, hsz,
    by rw [Circuit.depthWith_le_iff]; intro _; exact hdep,
    fun x => by funext _; exact hev x⟩

end Papers.lipics_itcs_2022_38
