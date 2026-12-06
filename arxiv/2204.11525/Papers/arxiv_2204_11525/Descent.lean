module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Argyrios Deligkas, Michail Fasoulakis,
   Evangelos Markakis, "A Polynomial-Time Algorithm for 1/3-Approximate Nash Equilibria in
   Bimatrix Games", arXiv:2204.11525, https://arxiv.org/abs/2204.11525. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11525.TsaknakisSpirakis
public import Papers.arxiv_2204_11525.SaddleBridge
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Executable Rounded `ρ`-Active-Set Descent Phase

This module implements the executable rounded outer descent phase `runDescent` of the
Tsaknakis–Spirakis / Deligkas–Fasoulakis–Markakis algorithm on `Cslib.GameTheory.BimatrixCode`.
Starting from `(e₀, e₀)` on the integer grid `1 / L` (`L = 2000 * (m + n) * s^2`, `s = k + 3`),
each step solves the `(1 / (12 * s))`-active saddle-point subproblem via `solveSaddleInt`. When
the primal value lowers regret by more than `1 / (2 * s)`, a rounded step of size `1 / (60 * s)`
strictly reduces `maxRegret` by at least `1 / (480 * s^2)`, guaranteeing termination within
`481 * s^2` steps with a certified `StationaryDualData c.toGame (3 / (4 * s)) (1 / (12 * s))`.

## Main definitions

* `Papers.arxiv_2204_11525.roundStep`, `Papers.arxiv_2204_11525.DescentState`,
  `Papers.arxiv_2204_11525.ScaledStrat`, `Papers.arxiv_2204_11525.descentStep`,
  `Papers.arxiv_2204_11525.runDescent`: rounded outer descent phase and strategy extraction.

## Main results

* `Papers.arxiv_2204_11525.roundStep_props`, `Papers.arxiv_2204_11525.maxRegret_l1_perturb`:
  `ℓ¹` rounding error and regret perturbation bounds.
* `Papers.arxiv_2204_11525.descent_iter_inv`, `Papers.arxiv_2204_11525.runDescent_spec`:
  reachable-prefix invariants (for polynomial-time analysis) and termination with a certified
  `StationaryDualData`.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Finset Matrix Mathlib.Tactic.Matrix

section RoundingAndPerturbation

/-- Grid denominator `L = 2000 * (m + n) * s^2` for outer descent iterates. -/
@[nolint defsWithUnderscore]
def descentGridL (c : BimatrixCode) (s : ℕ) : ℤ :=
  2000 * ((c.rows + c.cols : ℕ) : ℤ) * (s : ℤ) ^ 2

/-- Equation lemma for `descentGridL`. -/
theorem descentGridL_eq (c : BimatrixCode) (s : ℕ) :
    descentGridL c s = 2000 * ((c.rows + c.cols : ℕ) : ℤ) * (s : ℤ) ^ 2 := by
  rw [descentGridL]

/-- Inverse step size `E = 60 * s` (`ε = 1 / E = 1 / (60 * s)`). -/
@[nolint defsWithUnderscore]
def descentStepE (s : ℕ) : ℤ :=
  60 * (s : ℤ)

/-- Equation lemma for `descentStepE`. -/
theorem descentStepE_eq (s : ℕ) : descentStepE s = 60 * (s : ℤ) := by
  rw [descentStepE]

/-- Inner Regret Matching rounds `T = 512 * (m + n) * s^2`. -/
@[nolint defsWithUnderscore]
def saddleRoundsT (c : BimatrixCode) (s : ℕ) : ℕ :=
  512 * (c.rows + c.cols) * s ^ 2

/-- Equation lemma for `saddleRoundsT`. -/
theorem saddleRoundsT_eq (c : BimatrixCode) (s : ℕ) :
    saddleRoundsT c s = 512 * (c.rows + c.cols) * s ^ 2 := by
  rw [saddleRoundsT]

/-- Dual rounding grid `K = 2 * (m + n) * T`. -/
@[nolint defsWithUnderscore]
def saddleGridK (c : BimatrixCode) (s : ℕ) : ℤ :=
  2 * ((c.rows + c.cols : ℕ) : ℤ) * (saddleRoundsT c s : ℤ)

/-- Equation lemma for `saddleGridK`. -/
theorem saddleGridK_eq (c : BimatrixCode) (s : ℕ) :
    saddleGridK c s = 2 * ((c.rows + c.cols : ℕ) : ℤ) * (saddleRoundsT c s : ℤ) := by
  rw [saddleGridK]

/-- Outer descent iteration budget `481 * s^2`. -/
@[nolint defsWithUnderscore]
def descentIters (s : ℕ) : ℕ :=
  481 * s ^ 2

/-- Equation lemma for `descentIters`. -/
theorem descentIters_eq (s : ℕ) : descentIters s = 481 * s ^ 2 := by
  rw [descentIters]

/-- Round the convex combination `(1 - 1 / E) * (xNum / L) + (1 / E) * (xCount / T)` onto the
integer grid `1 / L` by floor division, placing the nonnegative remainder on coordinate `0`. -/
@[nolint defsWithUnderscore]
def roundStep (len : ℕ) (L E T : ℤ) (xNum xCount : List ℤ) : List ℤ :=
  let q := (List.range len).map fun i =>
    ((E - 1) * T * xNum.getD i 0 + L * xCount.getD i 0) / (E * T)
  let rem := L - q.sum
  (List.range len).map fun i => if i = 0 then q.getD i 0 + rem else q.getD i 0

/-- Equation lemma for `roundStep`. -/
theorem roundStep_eq (len : ℕ) (L E T : ℤ) (xNum xCount : List ℤ) :
    roundStep len L E T xNum xCount =
      let q := (List.range len).map fun i =>
        ((E - 1) * T * xNum.getD i 0 + L * xCount.getD i 0) / (E * T)
      let rem := L - q.sum
      (List.range len).map fun i => if i = 0 then q.getD i 0 + rem else q.getD i 0 := by
  rw [roundStep]

/-- Properties of `roundStep`: length `len`, nonnegativity, exact sum `L`, and `ℓ¹` rounding error
at most `2 * len / L` relative to `mix (1 - 1 / E) (scaledVec xNum L) (scaledVec xCount T)`. -/
theorem roundStep_props {len : ℕ} (hlen : 0 < len) {L E T : ℤ}
    (hL : 0 < L) (hE : 1 ≤ E) (hT : 0 < T) {xNum xCount : List ℤ}
    (hx_len : xNum.length = len) (hx_nn : ∀ a ∈ xNum, 0 ≤ a) (hx_sum : xNum.sum = L)
    (hc_len : xCount.length = len) (hc_nn : ∀ a ∈ xCount, 0 ≤ a) (hc_sum : xCount.sum = T) :
    let out := roundStep len L E T xNum xCount
    out.length = len ∧
    (∀ a ∈ out, 0 ≤ a) ∧
    out.sum = L ∧
    ∑ i : Fin len,
      |scaledVec (m := len) out L i -
        mix (1 - 1 / (E : ℝ)) (scaledVec (m := len) xNum L) (scaledVec (m := len) xCount T) i| ≤
      2 * (len : ℝ) / (L : ℝ) := by
  intro out
  have hET : 0 < E * T := by nlinarith
  set num : ℕ → ℤ := fun i => (E - 1) * T * xNum.getD i 0 + L * xCount.getD i 0
  set q := (List.range len).map fun i => num i / (E * T)
  set rem := L - q.sum
  have hq_len : q.length = len := by simp [q]
  have hq_get : ∀ i < len, q.getD i 0 = num i / (E * T) := fun i hi =>
    getD_map_range len (fun i => num i / (E * T)) 0 hi
  have hnum_nn : ∀ i < len, 0 ≤ num i := fun i hi => by
    have h1 := hx_nn _ (getD_mem_of_lt (hx_len.symm ▸ hi) 0)
    have h2 := hc_nn _ (getD_mem_of_lt (hc_len.symm ▸ hi) 0)
    have hET1 : 0 ≤ (E - 1) * T := mul_nonneg (by omega) hT.le
    dsimp only [num]; nlinarith
  have hnum_sum : ∑ i : Fin len, num i.1 = E * T * L := by
    simp only [num, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← list_sum_eq_fin_sum xNum hx_len 0, ← list_sum_eq_fin_sum xCount hc_len 0, hx_sum, hc_sum]
    ring
  have hq_nn : ∀ i < len, 0 ≤ q.getD i 0 := fun i hi => by
    rw [hq_get i hi]; exact Int.ediv_nonneg (hnum_nn i hi) hET.le
  have hq_mul_le : ∀ i < len, E * T * q.getD i 0 ≤ num i := fun i hi => by
    rw [hq_get i hi, mul_comm]; exact Int.ediv_mul_le _ hET.ne'
  have hq_lt : ∀ i < len, num i - E * T * q.getD i 0 < E * T := fun i hi => by
    rw [hq_get i hi]
    have hmod := Int.emod_lt_of_pos (num i) hET
    have hdiv := Int.mul_ediv_add_emod (num i) (E * T)
    linarith
  have hrem_nn : 0 ≤ rem := by
    have hsum_le : E * T * q.sum ≤ E * T * L := by
      rw [list_sum_eq_fin_sum q hq_len 0, Finset.mul_sum, ← hnum_sum]
      exact Finset.sum_le_sum fun i _ => hq_mul_le i.1 i.2
    have : q.sum ≤ L := by nlinarith
    linarith
  have hout_sum : out.sum = L := by
    dsimp only [out, roundStep]
    rw [sum_range_update_add len 0 hlen (fun i => q.getD i 0) rem,
      List.sum_map_range, ← list_sum_eq_fin_sum q hq_len 0]
    linarith
  have hout_get : ∀ i < len, out.getD i 0 = if i = 0 then q.getD i 0 + rem else q.getD i 0 :=
    fun i hi => getD_map_range len _ 0 hi
  refine ⟨by simp [out, roundStep], ?_, hout_sum, ?_⟩
  · intro a ha
    simp only [out, roundStep, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, hi, rfl⟩
    split_ifs <;> linarith [hq_nn i hi]
  · have hL_R : (0 : ℝ) < (L : ℝ) := Int.cast_pos.2 hL
    have hE_R : (0 : ℝ) < (E : ℝ) := by
      have : (0 : ℤ) < E := by omega
      exact Int.cast_pos.2 this
    have hT_R : (0 : ℝ) < (T : ℝ) := Int.cast_pos.2 hT
    have hETL_R : (0 : ℝ) < (E : ℝ) * (T : ℝ) * (L : ℝ) := by positivity
    let x1 : Fin len → ℝ :=
      mix (1 - 1 / (E : ℝ)) (scaledVec (m := len) xNum L) (scaledVec (m := len) xCount T)
    have hx1_eq : ∀ i : Fin len, x1 i = (num i.1 : ℝ) / ((E : ℝ) * (T : ℝ) * (L : ℝ)) := fun i => by
      dsimp only [x1, num]
      rw [mix_apply, scaledVec_apply, scaledVec_apply]
      push_cast
      field_simp [hE_R.ne', hT_R.ne', hL_R.ne']
      ring
    let d : Fin len → ℝ := fun i => x1 i - (q.getD i.1 0 : ℝ) / (L : ℝ)
    have hd_bounds : ∀ i : Fin len, 0 ≤ d i ∧ d i ≤ 1 / (L : ℝ) := fun i => by
      dsimp only [d]
      rw [hx1_eq i]
      have hdiff : (num i.1 : ℝ) / ((E : ℝ) * (T : ℝ) * (L : ℝ)) - (q.getD i.1 0 : ℝ) / (L : ℝ) =
          ((num i.1 : ℝ) - (E : ℝ) * (T : ℝ) * (q.getD i.1 0 : ℝ)) /
            ((E : ℝ) * (T : ℝ) * (L : ℝ)) := by
        field_simp [hE_R.ne', hT_R.ne', hL_R.ne']
      rw [hdiff]
      have h0 : (0 : ℝ) ≤ (num i.1 : ℝ) - (E : ℝ) * (T : ℝ) * (q.getD i.1 0 : ℝ) := by
        have h := hq_mul_le i.1 i.2
        have hR : ((E * T * q.getD i.1 0 : ℤ) : ℝ) ≤ (num i.1 : ℝ) := by exact_mod_cast h
        push_cast at hR; linarith
      have h1 : (num i.1 : ℝ) - (E : ℝ) * (T : ℝ) * (q.getD i.1 0 : ℝ) ≤ (E : ℝ) * (T : ℝ) := by
        have h := hq_lt i.1 i.2
        have hR : ((num i.1 - E * T * q.getD i.1 0 : ℤ) : ℝ) < ((E * T : ℤ) : ℝ) := by
          exact_mod_cast h
        push_cast at hR; linarith
      refine ⟨div_nonneg h0 hETL_R.le, ?_⟩
      rw [div_le_div_iff₀ hETL_R hL_R]
      nlinarith
    have hd_sum : ∑ i : Fin len, d i = (rem : ℝ) / (L : ℝ) := by
      simp only [d, hx1_eq, Finset.sum_sub_distrib, ← Finset.sum_div]
      have h1 : ∑ i : Fin len, (num i.1 : ℝ) = ((E * T * L : ℤ) : ℝ) := by
        rw [← hnum_sum]; push_cast; rfl
      have h2 : ∑ i : Fin len, (q.getD i.1 0 : ℝ) = (q.sum : ℝ) := by
        rw [list_sum_eq_fin_sum q hq_len 0]; push_cast; rfl
      rw [h1, h2]
      dsimp only [rem]
      push_cast
      field_simp [hE_R.ne', hT_R.ne', hL_R.ne']
    let i0 : Fin len := ⟨0, hlen⟩
    have hsplit := Finset.add_sum_erase (univ : Finset (Fin len))
      (fun i => |scaledVec (m := len) out L i - x1 i|) (mem_univ i0)
    have h0_eq : scaledVec (m := len) out L i0 - x1 i0 =
        ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i := by
      have hadd := Finset.add_sum_erase (univ : Finset (Fin len)) d (mem_univ i0)
      rw [scaledVec_apply, hout_get 0 hlen]
      simp only [↓reduceIte, Int.cast_add, add_div]
      have : d i0 = x1 i0 - (q.getD 0 0 : ℝ) / (L : ℝ) := rfl
      linarith
    have h0_nn : 0 ≤ ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i :=
      Finset.sum_nonneg fun i _ => (hd_bounds i).1
    have hrest_eq :
        ∑ i ∈ (univ : Finset (Fin len)).erase i0, |scaledVec (m := len) out L i - x1 i| =
          ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i.1 ≠ 0 := fun h => (mem_erase.1 hi).1 (Fin.ext h)
      rw [scaledVec_apply, hout_get i.1 i.2]
      simp only [hne, ↓reduceIte]
      have hneg : (q.getD i.1 0 : ℝ) / (L : ℝ) - x1 i = -d i := by dsimp only [d]; ring
      rw [hneg, abs_neg, abs_of_nonneg (hd_bounds i).1]
    have hrest_le : ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i ≤ (len : ℝ) / (L : ℝ) := by
      calc ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i
          ≤ ∑ _i ∈ (univ : Finset (Fin len)).erase i0, (1 / (L : ℝ)) :=
            Finset.sum_le_sum fun i _ => (hd_bounds i).2
        _ = (((univ : Finset (Fin len)).erase i0).card : ℝ) * (1 / (L : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (len : ℝ) * (1 / (L : ℝ)) := by
            have hcard : ((univ : Finset (Fin len)).erase i0).card ≤ len := by simp
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
        _ = (len : ℝ) / (L : ℝ) := by ring
    have habs0 : |scaledVec (m := len) out L i0 - x1 i0| =
        ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i := by
      rw [h0_eq, abs_of_nonneg h0_nn]
    have htot :
        ∑ i : Fin len, |scaledVec (m := len) out L i - x1 i| =
          2 * ∑ i ∈ (univ : Finset (Fin len)).erase i0, d i := by
      linarith
    change ∑ i : Fin len, |scaledVec (m := len) out L i - x1 i| ≤ 2 * (len : ℝ) / (L : ℝ)
    rw [htot, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hrest_le (by norm_num)

/-- `ℓ¹`-perturbation bound for `maxRegret` on a `[0, 1]`-normalized bimatrix game:
perturbing `x` by `ℓ¹`-distance `d₁` and `y` by `ℓ¹`-distance `d₂` increases `maxRegret`
by at most `2 * (d₁ + d₂)`. -/
theorem maxRegret_l1_perturb {M N : Type*} [Fintype M] [Fintype N] [Nonempty M] [Nonempty N]
    {G : BimatrixGame M N} (hG : IsNormalized G) {x x' : M → ℝ} {y y' : N → ℝ}
    (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (hx' : IsMixedStrategy x') (hy' : IsMixedStrategy y') :
    maxRegret G x' y' ≤
      maxRegret G x y + 2 * ((∑ i, |x' i - x i|) + (∑ j, |y' j - y j|)) := by
  set d1 := ∑ i, |x' i - x i|
  set d2 := ∑ j, |y' j - y j|
  have hd1 : 0 ≤ d1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hd2 : 0 ≤ d2 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hAy : ∀ i, |(G.A *ᵥ y') i - (G.A *ᵥ y) i| ≤ d2 := fun i => by
    have hdiff : (G.A *ᵥ y') i - (G.A *ᵥ y) i = ∑ j, G.A i j * (y' j - y j) := by
      simp only [mulVec, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff]
    calc |∑ j, G.A i j * (y' j - y j)|
        ≤ ∑ j, |G.A i j * (y' j - y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |y' j - y j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_of_nonneg (hG.A_nonneg i j)]
          nlinarith [hG.A_le_one i j, abs_nonneg (y' j - y j)]
  have hBx : ∀ j, |(x' ᵥ* G.B) j - (x ᵥ* G.B) j| ≤ d1 := fun j => by
    have hdiff : (x' ᵥ* G.B) j - (x ᵥ* G.B) j = ∑ i, (x' i - x i) * G.B i j := by
      simp only [vecMul, dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc |∑ i, (x' i - x i) * G.B i j|
        ≤ ∑ i, |(x' i - x i) * G.B i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |x' i - x i| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul, abs_of_nonneg (hG.B_nonneg i j)]
          nlinarith [hG.B_le_one i j, abs_nonneg (x' i - x i)]
  have hmaxR : maxRowPayoff G y' ≤ maxRowPayoff G y + d2 := by
    rw [maxRowPayoff_le_iff]
    intro i
    have h1 := (abs_le.1 (hAy i)).2
    have h2 := mulVec_A_le_maxRowPayoff G y i
    linarith
  have hmaxC : maxColPayoff G x' ≤ maxColPayoff G x + d1 := by
    rw [maxColPayoff_le_iff]
    intro j
    have h1 := (abs_le.1 (hBx j)).2
    have h2 := vecMul_B_le_maxColPayoff G x j
    linarith
  have hpay1 : G.payoff₁ x y - G.payoff₁ x' y' ≤ d1 + d2 := by
    have : G.payoff₁ x y - G.payoff₁ x' y' =
        (G.payoff₁ x y - G.payoff₁ x' y) + (G.payoff₁ x' y - G.payoff₁ x' y') := by ring
    have h1 : G.payoff₁ x y - G.payoff₁ x' y ≤ d1 := by
      have heq : G.payoff₁ x y - G.payoff₁ x' y = ∑ i, (x i - x' i) * (G.A *ᵥ y) i := by
        simp only [BimatrixGame.payoff₁_eq_dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]
      calc ∑ i, (x i - x' i) * (G.A *ᵥ y) i
          ≤ ∑ i, |(x i - x' i) * (G.A *ᵥ y) i| := Finset.sum_le_sum fun i _ => le_abs_self _
        _ ≤ ∑ i, |x' i - x i| := Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (mulVec_A_nonneg hG hy i)]
            nlinarith [mulVec_A_le_one hG hy i, abs_nonneg (x' i - x i)]
    have h2 : G.payoff₁ x' y - G.payoff₁ x' y' ≤ d2 := by
      have heq : G.payoff₁ x' y - G.payoff₁ x' y' =
          ∑ i, x' i * ((G.A *ᵥ y) i - (G.A *ᵥ y') i) := by
        simp only [BimatrixGame.payoff₁_eq_dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]
      calc ∑ i, x' i * ((G.A *ᵥ y) i - (G.A *ᵥ y') i)
          ≤ ∑ i, x' i * d2 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hAy i)).1]) (hx'.nonneg i)
        _ = d2 := by rw [← Finset.sum_mul, hx'.sum_eq_one, one_mul]
    linarith
  have hpay2 : G.payoff₂ x y - G.payoff₂ x' y' ≤ d1 + d2 := by
    have : G.payoff₂ x y - G.payoff₂ x' y' =
        (G.payoff₂ x y - G.payoff₂ x y') + (G.payoff₂ x y' - G.payoff₂ x' y') := by ring
    have h1 : G.payoff₂ x y - G.payoff₂ x y' ≤ d2 := by
      have heq : G.payoff₂ x y - G.payoff₂ x y' = ∑ j, (y j - y' j) * (x ᵥ* G.B) j := by
        simp only [BimatrixGame.payoff₂_eq_dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc ∑ j, (y j - y' j) * (x ᵥ* G.B) j
          ≤ ∑ j, |(y j - y' j) * (x ᵥ* G.B) j| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ j, |y' j - y j| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_sub_comm, abs_of_nonneg (vecMul_B_nonneg hG hx j)]
            nlinarith [vecMul_B_le_one hG hx j, abs_nonneg (y' j - y j)]
    have h2 : G.payoff₂ x y' - G.payoff₂ x' y' ≤ d1 := by
      have heq : G.payoff₂ x y' - G.payoff₂ x' y' =
          ∑ j, y' j * ((x ᵥ* G.B) j - (x' ᵥ* G.B) j) := by
        simp only [BimatrixGame.payoff₂_eq_dotProduct, dotProduct, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      calc ∑ j, y' j * ((x ᵥ* G.B) j - (x' ᵥ* G.B) j)
          ≤ ∑ j, y' j * d1 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hBx j)).1]) (hy'.nonneg j)
        _ = d1 := by rw [← Finset.sum_mul, hy'.sum_eq_one, one_mul]
    linarith
  rw [maxRegret_eq]
  refine max_le ?_ ?_
  · rw [rowRegret_eq]
    have hmr := rowRegret_le_maxRegret G x y
    rw [rowRegret_eq] at hmr
    linarith
  · rw [colRegret_eq]
    have hmc := colRegret_le_maxRegret G x y
    rw [colRegret_eq] at hmc
    linarith

end RoundingAndPerturbation

section OuterDescent

/-- Mutable state of the executable rounded outer descent phase. -/
@[ext]
structure DescentState where
  /-- Whether a stationary dual certificate has been found. -/
  stopped : Bool
  /-- Current row strategy numerators over `descentGridL c s` (length `c.rows`). -/
  xNum : List ℤ
  /-- Current column strategy numerators over `descentGridL c s` (length `c.cols`). -/
  yNum : List ℤ
  /-- Dual row weights over `T * K` recorded upon stopping (length `c.rows`). -/
  pNum : List ℤ
  /-- Dual column weights over `T * K` recorded upon stopping (length `c.cols`). -/
  qNum : List ℤ
deriving DecidableEq

attribute [nolint defsWithUnderscore] DescentState.stopped DescentState.xNum DescentState.yNum
  DescentState.pNum DescentState.qNum instDecidableEqDescentState
  instDecidableEqDescentState.decEq

/-- Integer-scaled rational mixed strategy `(vec, den)` representing `i ↦ vec[i] / den`. -/
@[ext]
structure ScaledStrat where
  /-- Nonnegative integer numerators. -/
  vec : List ℤ
  /-- Positive common denominator equal to `vec.sum`. -/
  den : ℤ
deriving DecidableEq

attribute [nolint defsWithUnderscore] ScaledStrat.vec ScaledStrat.den
  instDecidableEqScaledStrat instDecidableEqScaledStrat.decEq

/-- Validity predicate for an integer-scaled mixed strategy of length `m`. -/
@[expose, nolint defsWithUnderscore] def ScaledStrat.Valid (m : ℕ) (u : ScaledStrat) : Prop :=
  u.vec.length = m ∧ (∀ a ∈ u.vec, 0 ≤ a) ∧ 0 < u.den ∧ u.vec.sum = u.den

/-- Extract dual row strategy `w` from a stopped `DescentState` (using a pure best response to
`y_s` if `pNum.sum = 0`). -/
@[nolint defsWithUnderscore]
def extractRowDual (c : BimatrixCode) (st : DescentState) : ScaledStrat :=
  let sP := st.pNum.sum
  if 0 < sP then ⟨st.pNum, sP⟩
  else ⟨unitVec c.rows (argmaxIdx (matVecInt c.rows c.cols (clearMatA c) st.yNum)), 1⟩

/-- Equation lemma for `extractRowDual`. -/
theorem extractRowDual_eq (c : BimatrixCode) (st : DescentState) :
    extractRowDual c st =
      let sP := st.pNum.sum
      if 0 < sP then ⟨st.pNum, sP⟩
      else ⟨unitVec c.rows (argmaxIdx (matVecInt c.rows c.cols (clearMatA c) st.yNum)), 1⟩ := by
  rw [extractRowDual]

/-- Extract dual column strategy `z` from a stopped `DescentState` (using a pure best response to
`x_s` if `qNum.sum = 0`). -/
@[nolint defsWithUnderscore]
def extractColDual (c : BimatrixCode) (st : DescentState) : ScaledStrat :=
  let sQ := st.qNum.sum
  if 0 < sQ then ⟨st.qNum, sQ⟩
  else
    ⟨unitVec c.cols
      (argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) st.xNum)), 1⟩

/-- Equation lemma for `extractColDual`. -/
theorem extractColDual_eq (c : BimatrixCode) (st : DescentState) :
    extractColDual c st =
      let sQ := st.qNum.sum
      if 0 < sQ then ⟨st.qNum, sQ⟩
      else
        ⟨unitVec c.cols
          (argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) st.xNum)),
          1⟩ := by
  rw [extractColDual]

/-- Initial state of the outer descent phase: pure profile `(e₀, e₀)` on grid `descentGridL c s`. -/
@[nolint defsWithUnderscore]
def descentInit (c : BimatrixCode) (s : ℕ) : DescentState :=
  let L := descentGridL c s
  { stopped := false
    xNum := (List.range c.rows).map fun i => if i = 0 then L else 0
    yNum := (List.range c.cols).map fun j => if j = 0 then L else 0
    pNum := List.replicate c.rows 0
    qNum := List.replicate c.cols 0 }

/-- Equation lemma for `descentInit`. -/
theorem descentInit_eq (c : BimatrixCode) (s : ℕ) :
    descentInit c s =
      let L := descentGridL c s
      { stopped := false
        xNum := (List.range c.rows).map fun i => if i = 0 then L else 0
        yNum := (List.range c.cols).map fun j => if j = 0 then L else 0
        pNum := List.replicate c.rows 0
        qNum := List.replicate c.cols 0 } := by
  rw [descentInit]

/-- One step of the executable rounded `ρ`-active-set descent phase. -/
@[nolint defsWithUnderscore]
def descentStep (c : BimatrixCode) (s : ℕ) (st : DescentState) : DescentState :=
  if st.stopped then st
  else
    let L := descentGridL c s
    let E := descentStepE s
    let T := saddleRoundsT c s
    let K := saddleGridK c s
    let P := mkSaddleParam c s L K st.xNum st.yNum
    let sol := solveSaddleInt P T
    let gInt := gridMaxRegretInt c L st.xNum st.yNum
    let S := c.clearScale * L * L
    if 4 * (s : ℤ) * (sol.valSum - (T : ℤ) * K * gInt) < -3 * (T : ℤ) * K * S then
      { stopped := false
        xNum := roundStep c.rows L E T st.xNum sol.xCount
        yNum := roundStep c.cols L E T st.yNum sol.yCount
        pNum := st.pNum
        qNum := st.qNum }
    else
      { stopped := true
        xNum := st.xNum
        yNum := st.yNum
        pNum := sol.uSum.take c.rows
        qNum := sol.uSum.drop c.rows }

/-- Equation lemma for `descentStep`. -/
theorem descentStep_eq (c : BimatrixCode) (s : ℕ) (st : DescentState) :
    descentStep c s st =
      if st.stopped then st
      else
        let L := descentGridL c s
        let E := descentStepE s
        let T := saddleRoundsT c s
        let K := saddleGridK c s
        let P := mkSaddleParam c s L K st.xNum st.yNum
        let sol := solveSaddleInt P T
        let gInt := gridMaxRegretInt c L st.xNum st.yNum
        let S := c.clearScale * L * L
        if 4 * (s : ℤ) * (sol.valSum - (T : ℤ) * K * gInt) < -3 * (T : ℤ) * K * S then
          { stopped := false
            xNum := roundStep c.rows L E T st.xNum sol.xCount
            yNum := roundStep c.cols L E T st.yNum sol.yCount
            pNum := st.pNum
            qNum := st.qNum }
        else
          { stopped := true
            xNum := st.xNum
            yNum := st.yNum
            pNum := sol.uSum.take c.rows
            qNum := sol.uSum.drop c.rows } := by
  rw [descentStep]

/-- Execute the rounded descent phase for precision `k` (`s = k + 3`). Returns immediately with
`0` iterations if `c` is not normalized. -/
@[nolint defsWithUnderscore]
def runDescent (k : ℕ) (c : BimatrixCode) : DescentState :=
  let s := k + 3
  (descentStep c s)^[if isNormalizedB c then descentIters s else 0] (descentInit c s)

/-- Equation lemma for `runDescent`. -/
theorem runDescent_eq (k : ℕ) (c : BimatrixCode) :
    runDescent k c =
      (descentStep c (k + 3))^[if isNormalizedB c then descentIters (k + 3) else 0]
        (descentInit c (k + 3)) := by
  rw [runDescent]

/-- Inductive invariant of the outer rounded descent loop at iteration `t`. -/
structure DescentInv (c : BimatrixCode) (hc : IsNormalizedCode c) (s t : ℕ)
    (st : DescentState) : Prop where
  /-- `xNum` is a valid grid strategy of length `c.rows` and sum `L`. -/
  hx_len : st.xNum.length = c.rows
  hx_nn : ∀ a ∈ st.xNum, 0 ≤ a
  hx_sum : st.xNum.sum = descentGridL c s
  /-- `yNum` is a valid grid strategy of length `c.cols` and sum `L`. -/
  hy_len : st.yNum.length = c.cols
  hy_nn : ∀ a ∈ st.yNum, 0 ≤ a
  hy_sum : st.yNum.sum = descentGridL c s
  /-- `pNum` and `qNum` have fixed lengths and bounded nonnegative entries. -/
  hp_len : st.pNum.length = c.rows
  hp_nn : ∀ a ∈ st.pNum, 0 ≤ a
  hp_sum : st.pNum.sum ≤ (saddleRoundsT c s : ℤ) * saddleGridK c s
  hq_len : st.qNum.length = c.cols
  hq_nn : ∀ a ∈ st.qNum, 0 ≤ a
  hq_sum : st.qNum.sum ≤ (saddleRoundsT c s : ℤ) * saddleGridK c s
  /-- While not stopped, `maxRegret` drops by at least `1 / (480 * s^2)` per step. -/
  hprog :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    st.stopped = false →
      maxRegret c.toGame (scaledVec st.xNum (descentGridL c s))
          (scaledVec st.yNum (descentGridL c s)) ≤
        1 - (t : ℝ) / (480 * (s : ℝ) ^ 2)
  /-- Once stopped, the extracted strategies form a valid `StationaryDualData`. -/
  hcert :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    st.stopped = true →
      (extractRowDual c st).Valid c.rows ∧
      (extractColDual c st).Valid c.cols ∧
      ∃ D : StationaryDualData c.toGame (3 / (4 * (s : ℝ))) (1 / (12 * (s : ℝ))),
        D.x_s = scaledVec st.xNum (descentGridL c s) ∧
        D.y_s = scaledVec st.yNum (descentGridL c s) ∧
        D.w = scaledVec (extractRowDual c st).vec (extractRowDual c st).den ∧
        D.z = scaledVec (extractColDual c st).vec (extractColDual c st).den

/-- Base case: `descentInit c s` satisfies `DescentInv c hc s 0`. -/
private lemma descentInit_inv {c : BimatrixCode} (hc : IsNormalizedCode c) {s : ℕ} (hs : 3 ≤ s) :
    DescentInv c hc s 0 (descentInit c s) := by
  have hm := hc.rows_pos
  have hn := hc.cols_pos
  have hL : 0 < descentGridL c s := by dsimp only [descentGridL]; positivity
  have hTK : 0 ≤ (saddleRoundsT c s : ℤ) * saddleGridK c s := by
    dsimp only [saddleRoundsT, saddleGridK]; positivity
  have hx_len : (descentInit c s).xNum.length = c.rows := by simp [descentInit]
  have hy_len : (descentInit c s).yNum.length = c.cols := by simp [descentInit]
  have hx_nn : ∀ a ∈ (descentInit c s).xNum, 0 ≤ a := by
    intro a ha; simp only [descentInit, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, -, rfl⟩; split_ifs <;> linarith
  have hy_nn : ∀ a ∈ (descentInit c s).yNum, 0 ≤ a := by
    intro a ha; simp only [descentInit, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨j, -, rfl⟩; split_ifs <;> linarith
  have hx_sum : (descentInit c s).xNum.sum = descentGridL c s := by
    dsimp only [descentInit]
    have h := sum_range_update_add c.rows 0 hm (fun _ => (0 : ℤ)) (descentGridL c s)
    simpa only [zero_add, List.map_const', List.sum_replicate, smul_zero] using h
  have hy_sum : (descentInit c s).yNum.sum = descentGridL c s := by
    dsimp only [descentInit]
    have h := sum_range_update_add c.cols 0 hn (fun _ => (0 : ℤ)) (descentGridL c s)
    simpa only [zero_add, List.map_const', List.sum_replicate, smul_zero] using h
  refine
    { hx_len := hx_len, hx_nn := hx_nn, hx_sum := hx_sum
      hy_len := hy_len, hy_nn := hy_nn, hy_sum := hy_sum
      hp_len := by simp [descentInit]
      hp_nn := by simp [descentInit]
      hp_sum := by simpa [descentInit] using hTK
      hq_len := by simp [descentInit]
      hq_nn := by simp [descentInit]
      hq_sum := by simpa [descentInit] using hTK
      hprog := ?_
      hcert := ?_ }
  · intro _ _ _
    have hx := isMixedStrategy_scaledVec hx_len hx_nn hL hx_sum
    have hy := isMixedStrategy_scaledVec hy_len hy_nn hL hy_sum
    have hle := maxRegret_le_one hc.toGame_isNormalized hx hy
    simpa using hle
  · intro _ _ h; simp [descentInit] at h

/-- Construct `StationaryDualData` from the stopping branch of `descentStep`. -/
private lemma stopped_stationary_cert {c : BimatrixCode} (hc : IsNormalizedCode c) {s : ℕ}
    (hs : 3 ≤ s) {xNum yNum : List ℤ}
    (hx_len : xNum.length = c.rows) (hx_nn : ∀ a ∈ xNum, 0 ≤ a)
    (hx_sum : xNum.sum = descentGridL c s)
    (hy_len : yNum.length = c.cols) (hy_nn : ∀ a ∈ yNum, 0 ≤ a)
    (hy_sum : yNum.sum = descentGridL c s)
    (hstop : ¬ (4 * (s : ℤ) * ((solveSaddleInt (mkSaddleParam c s (descentGridL c s)
        (saddleGridK c s) xNum yNum) (saddleRoundsT c s)).valSum -
        (saddleRoundsT c s : ℤ) * saddleGridK c s *
          gridMaxRegretInt c (descentGridL c s) xNum yNum) <
      -3 * (saddleRoundsT c s : ℤ) * saddleGridK c s *
        (c.clearScale * descentGridL c s * descentGridL c s))) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let sol := solveSaddleInt (mkSaddleParam c s (descentGridL c s) (saddleGridK c s) xNum yNum)
      (saddleRoundsT c s)
    let st' : DescentState :=
      { stopped := true, xNum := xNum, yNum := yNum,
        pNum := sol.uSum.take c.rows, qNum := sol.uSum.drop c.rows }
    (extractRowDual c st').Valid c.rows ∧
    (extractColDual c st').Valid c.cols ∧
    ∃ D : StationaryDualData c.toGame (3 / (4 * (s : ℝ))) (1 / (12 * (s : ℝ))),
      D.x_s = scaledVec xNum (descentGridL c s) ∧
      D.y_s = scaledVec yNum (descentGridL c s) ∧
      D.w = scaledVec (extractRowDual c st').vec (extractRowDual c st').den ∧
      D.z = scaledVec (extractColDual c st').vec (extractColDual c st').den := by
  intro _ _ sol st'
  have hm := hc.rows_pos
  have hn := hc.cols_pos
  have hs0 : 0 < s := by omega
  set L := descentGridL c s
  set T := saddleRoundsT c s
  set K := saddleGridK c s
  set P := mkSaddleParam c s L K xNum yNum
  have hL : 0 < L := by dsimp only [L, descentGridL]; positivity
  have hT : 0 < T := by dsimp only [T, saddleRoundsT]; positivity
  have hK : 0 < K := by dsimp only [K, saddleGridK]; positivity
  have : 0 < (T : ℤ) * K := by positivity
  have hP := mkSaddleParam_valid hc (s := s) hL hK hx_len hx_nn hx_sum hy_len hy_nn hy_sum
  have hinv : SaddleInv P (c.clearScale * L * L) T sol :=
    solveSaddleInt_inv hP (by simp [P, K, saddleGridK, T])
  obtain ⟨-, hdual⟩ := solveSaddleInt_primal_dual hc hs0 hL hx_len hx_nn hx_sum hy_len hy_nn hy_sum
  obtain ⟨hActI, hActJ⟩ := mkSaddleParam_active_iff hc hs0 hL (K := K) (xNum := xNum) (yNum := yNum)
  set x := scaledVec (m := c.rows) xNum L
  set y := scaledVec (m := c.cols) yNum L
  have hx : IsMixedStrategy x := isMixedStrategy_scaledVec hx_len hx_nn hL hx_sum
  have hy : IsMixedStrategy y := isMixedStrategy_scaledVec hy_len hy_nn hL hy_sum
  have hp_len : st'.pNum.length = c.rows := by
    have : sol.uSum.length = c.rows + c.cols := by simpa [P] using hinv.hu_len
    simp [st', this]
  have hq_len : st'.qNum.length = c.cols := by
    have : sol.uSum.length = c.rows + c.cols := by simpa [P] using hinv.hu_len
    simp [st', this]
  have hp_nn : ∀ a ∈ st'.pNum, 0 ≤ a := fun a ha => hinv.hu_nn a (List.mem_of_mem_take ha)
  have hq_nn : ∀ a ∈ st'.qNum, 0 ≤ a := fun a ha => hinv.hu_nn a (List.mem_of_mem_drop ha)
  have hpq_sum : st'.pNum.sum + st'.qNum.sum = (T : ℤ) * K := by
    dsimp only [st']
    rw [← List.sum_append, List.take_append_drop]
    simpa [P] using hinv.hu_sum
  have hp_get : ∀ i : Fin c.rows, st'.pNum.getD i.1 0 = sol.uSum.getD i.1 0 := fun i => by
    have hu_len : sol.uSum.length = c.rows + c.cols := by simpa [P] using hinv.hu_len
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take,
      List.getD_eq_getElem _ _ (by omega)]
  have hq_get : ∀ j : Fin c.cols,
      st'.qNum.getD j.1 0 = sol.uSum.getD (c.rows + j.1) 0 := fun j => by
    have hu_len : sol.uSum.length = c.rows + c.cols := by simpa [P] using hinv.hu_len
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
  have hAy_len : (matVecInt c.rows c.cols (clearMatA c) yNum).length = c.rows :=
    length_matVecInt _ _ _ _
  have hxB_len :
      (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum).length = c.cols :=
    length_matVecInt _ _ _ _
  have hiMax : argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum) < c.rows := by
    have h := argmaxIdx_lt (by rw [hAy_len]; exact hm); omega
  have hjMax :
      argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum) <
        c.cols := by
    have h := argmaxIdx_lt (by rw [hxB_len]; exact hn); omega
  have hw_val : (extractRowDual c st').Valid c.rows := by
    dsimp only [extractRowDual]
    split_ifs with hsp
    · exact ⟨hp_len, hp_nn, hsp, rfl⟩
    · exact ⟨length_unitVec _ _, unitVec_nonneg _ _, by norm_num, sum_unitVec hiMax⟩
  have hz_val : (extractColDual c st').Valid c.cols := by
    dsimp only [extractColDual]
    split_ifs with hsq
    · exact ⟨hq_len, hq_nn, hsq, rfl⟩
    · exact ⟨length_unitVec _ _, unitVec_nonneg _ _, by norm_num, sum_unitVec hjMax⟩
  have hw_mix : IsMixedStrategy (scaledVec (m := c.rows) (extractRowDual c st').vec
      (extractRowDual c st').den) :=
    isMixedStrategy_scaledVec hw_val.1 hw_val.2.1 hw_val.2.2.1 hw_val.2.2.2
  have hz_mix : IsMixedStrategy (scaledVec (m := c.cols) (extractColDual c st').vec
      (extractColDual c st').den) :=
    isMixedStrategy_scaledVec hz_val.1 hz_val.2.1 hz_val.2.2.1 hz_val.2.2.2
  set w := scaledVec (m := c.rows) (extractRowDual c st').vec (extractRowDual c st').den
  set z := scaledVec (m := c.cols) (extractColDual c st').vec (extractColDual c st').den
  set Pwt : ℝ := (st'.pNum.sum : ℝ) / ((T : ℝ) * (K : ℝ))
  have hsP_nn : 0 ≤ st'.pNum.sum := by
    rw [list_sum_eq_fin_sum st'.pNum hp_len 0]
    exact Finset.sum_nonneg fun i _ => hp_nn _ (getD_mem_of_lt (hp_len.symm ▸ i.2) 0)
  have hsQ_nn : 0 ≤ st'.qNum.sum := by
    rw [list_sum_eq_fin_sum st'.qNum hq_len 0]
    exact Finset.sum_nonneg fun j _ => hq_nn _ (getD_mem_of_lt (hq_len.symm ▸ j.2) 0)
  have hTK_R : (0 : ℝ) < (T : ℝ) * (K : ℝ) := by positivity
  have hPwt0 : 0 ≤ Pwt := div_nonneg (Int.cast_nonneg hsP_nn) hTK_R.le
  have h1Pwt : 1 - Pwt = (st'.qNum.sum : ℝ) / ((T : ℝ) * (K : ℝ)) := by
    dsimp only [Pwt]
    have hsumR : (st'.pNum.sum : ℝ) + (st'.qNum.sum : ℝ) = (T : ℝ) * (K : ℝ) := by
      exact_mod_cast hpq_sum
    field_simp [hTK_R.ne']
    linarith
  have hPwt1 : Pwt ≤ 1 := by
    have : 0 ≤ (st'.qNum.sum : ℝ) / ((T : ℝ) * (K : ℝ)) :=
      div_nonneg (Int.cast_nonneg hsQ_nn) hTK_R.le
    linarith
  -- `ρ`-approximate best response for `w` against `y`
  have hw_br : rowRegret c.toGame w y ≤ 1 / (12 * (s : ℝ)) := by
    rw [rowRegret_eq, sub_le_iff_le_add]
    by_cases hsp : 0 < st'.pNum.sum
    · have hw_eq : ∀ i : Fin c.rows, w i = (st'.pNum.getD i.1 0 : ℝ) / (st'.pNum.sum : ℝ) := by
        intro i; dsimp only [w, extractRowDual]; simp only [hsp, ↓reduceIte, scaledVec_apply]
      rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct]
      have hterm : ∀ i : Fin c.rows,
          w i * (maxRowPayoff c.toGame y - 1 / (12 * (s : ℝ))) ≤ w i * (c.toGame.A *ᵥ y) i := by
        intro i
        by_cases hact : P.active.getD i.1 false = true
        · have hge := (hActI i).1 hact
          have hmr := rowRegret_le_maxRegret c.toGame x y
          rw [rowRegret_eq] at hmr
          exact mul_le_mul_of_nonneg_left (by linarith) (hw_mix.nonneg i)
        · have hfalse : P.active.getD i.1 false = false := Bool.eq_false_iff.2 hact
          have hu0 := hinv.hu_supp i.1 (by simp only [P, mkSaddleParam_m, mkSaddleParam_n]; omega)
            hfalse
          have hw0 : w i = 0 := by rw [hw_eq i, hp_get i, hu0]; simp
          rw [hw0, zero_mul, zero_mul]
      have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin c.rows))) fun i _ => hterm i
      rw [← Finset.sum_mul, hw_mix.sum_eq_one, one_mul] at hsum
      linarith
    · have hw_eq : w = Pi.single (⟨argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum), hiMax⟩ :
          Fin c.rows) 1 := by
        dsimp only [w, extractRowDual]
        simp only [hsp, ↓reduceIte]
        exact scaledVec_unitVec hiMax
      rw [hw_eq, payoff₁_single]
      have hmax := maxListInt_clearMatA_cast hc.wellFormed yNum hL
      have hmv := matVecInt_clearMatA_cast hc.wellFormed yNum hL.ne'
        ⟨argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum), hiMax⟩
      rw [maxListInt_eq] at hmax
      have hDL : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) :=
        mul_pos (Int.cast_pos.2 (BimatrixCode.clearScale_pos c)) (Int.cast_pos.2 hL)
      have heq : (c.toGame.A *ᵥ y)
          ⟨argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum), hiMax⟩ =
          maxRowPayoff c.toGame y :=
        mul_left_cancel₀ hDL.ne' (by linarith)
      rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (12 * (s : ℝ)) by positivity]
  -- `ρ`-approximate best response for `z` against `x`
  have hz_br : colRegret c.toGame x z ≤ 1 / (12 * (s : ℝ)) := by
    rw [colRegret_eq, sub_le_iff_le_add]
    by_cases hsq : 0 < st'.qNum.sum
    · have hz_eq : ∀ j : Fin c.cols, z j = (st'.qNum.getD j.1 0 : ℝ) / (st'.qNum.sum : ℝ) := by
        intro j; dsimp only [z, extractColDual]; simp only [hsq, ↓reduceIte, scaledVec_apply]
      rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct]
      have hterm : ∀ j : Fin c.cols,
          z j * (maxColPayoff c.toGame x - 1 / (12 * (s : ℝ))) ≤ z j * (x ᵥ* c.toGame.B) j := by
        intro j
        by_cases hact : P.active.getD (c.rows + j.1) false = true
        · have hge := (hActJ j).1 hact
          have hmc := colRegret_le_maxRegret c.toGame x y
          rw [colRegret_eq] at hmc
          exact mul_le_mul_of_nonneg_left (by linarith) (hz_mix.nonneg j)
        · have hfalse : P.active.getD (c.rows + j.1) false = false := Bool.eq_false_iff.2 hact
          have hu0 := hinv.hu_supp (c.rows + j.1)
            (by simp only [P, mkSaddleParam_m, mkSaddleParam_n]; omega) hfalse
          have hz0 : z j = 0 := by rw [hz_eq j, hq_get j, hu0]; simp
          rw [hz0, zero_mul, zero_mul]
      have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin c.cols))) fun j _ => hterm j
      rw [← Finset.sum_mul, hz_mix.sum_eq_one, one_mul] at hsum
      linarith
    · have hz_eq : z = Pi.single (⟨argmaxIdx (matVecInt c.cols c.rows
          (transposeInt c.rows c.cols (clearMatB c)) xNum), hjMax⟩ : Fin c.cols) 1 := by
        dsimp only [z, extractColDual]
        simp only [hsq, ↓reduceIte]
        exact scaledVec_unitVec hjMax
      rw [hz_eq, payoff₂_single]
      have hmax := maxListInt_transposeB_cast hc.wellFormed xNum hL
      have hmv := matVecInt_transposeB_cast hc.wellFormed xNum hL.ne'
        ⟨argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum), hjMax⟩
      rw [maxListInt_eq] at hmax
      have hDL : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) :=
        mul_pos (Int.cast_pos.2 (BimatrixCode.clearScale_pos c)) (Int.cast_pos.2 hL)
      have heq : (x ᵥ* c.toGame.B)
          ⟨argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum),
            hjMax⟩ = maxColPayoff c.toGame x :=
        mul_left_cancel₀ hDL.ne' (by linarith)
      rw [heq]; linarith [show (0 : ℝ) ≤ 1 / (12 * (s : ℝ)) by positivity]
  -- Stopping inequality gives `maxRegret c.toGame x y ≤ γHat + 3 / (4 * s)`
  have hstop_ge :
      maxRegret c.toGame x y ≤
        (sol.valSum : ℝ) / ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
          3 / (4 * (s : ℝ)) := by
    push Not at hstop
    have hR : ((-3 * (T : ℤ) * K * (c.clearScale * L * L) : ℤ) : ℝ) ≤
        ((4 * (s : ℤ) * (sol.valSum - (T : ℤ) * K * gridMaxRegretInt c L xNum yNum) : ℤ) : ℝ) := by
      exact_mod_cast hstop
    have hgCast := gridMaxRegretInt_cast hc.wellFormed hL xNum yNum
    have hS : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) := by
      have := BimatrixCode.clearScale_pos c; positivity
    have hTKS : (0 : ℝ) < (T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) := by
      positivity
    have h4s : (0 : ℝ) < 4 * (s : ℝ) := by positivity
    push_cast at hR
    rw [hgCast] at hR
    have hscale : (0 : ℝ) < 4 * (s : ℝ) *
        ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) := mul_pos h4s hTKS
    have hmul :
        4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
          maxRegret c.toGame x y ≤
        4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
          ((sol.valSum : ℝ) / ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
            3 / (4 * (s : ℝ))) := by
      have hrhs :
          4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
            ((sol.valSum : ℝ) / ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
              3 / (4 * (s : ℝ))) =
          4 * (s : ℝ) * (sol.valSum : ℝ) +
            3 * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) := by
        rw [mul_add]
        have h1 :
            4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
              ((sol.valSum : ℝ) /
                ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)))) =
            4 * (s : ℝ) * (sol.valSum : ℝ) := by
          rw [mul_assoc, mul_div_cancel₀ _ hTKS.ne']
        have h2 :
            4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
              (3 / (4 * (s : ℝ))) =
            3 * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) := by
          rw [mul_comm (4 * (s : ℝ)), mul_assoc, mul_div_cancel₀ _ h4s.ne']; ring
        rw [h1, h2]
      rw [hrhs]
      linarith
    exact le_of_mul_le_mul_left hmul hscale
  -- Coordinate weight identities `sol.uSum[i] / (T * K) = Pwt * w i` and
  -- `sol.uSum[m+j] / (T * K) = (1 - Pwt) * z j`
  have hwtI : ∀ i : Fin c.rows,
      (sol.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ)) = Pwt * w i := fun i => by
    rw [← hp_get i]
    by_cases hsp : 0 < st'.pNum.sum
    · have hspR : (st'.pNum.sum : ℝ) ≠ 0 := Int.cast_ne_zero.2 hsp.ne'
      dsimp only [Pwt, w, extractRowDual]
      simp only [hsp, ↓reduceIte, scaledVec_apply]
      field_simp [hTK_R.ne', hspR]
    · have hsp0 : st'.pNum.sum = 0 := le_antisymm (not_lt.1 hsp) hsP_nn
      have hp0 : st'.pNum.getD i.1 0 = 0 := by
        have hsum : ∑ r : Fin c.rows, st'.pNum.getD r.1 0 = 0 := by
          rw [← list_sum_eq_fin_sum st'.pNum hp_len 0]; exact hsp0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          hp_nn _ (getD_mem_of_lt (hp_len.symm ▸ r.2) 0))).1 hsum i (mem_univ _)
      rw [hp0]; dsimp only [Pwt]; rw [hsp0]; simp
  have hwtJ : ∀ j : Fin c.cols,
      (sol.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ)) = (1 - Pwt) * z j := fun j => by
    rw [← hq_get j, h1Pwt]
    by_cases hsq : 0 < st'.qNum.sum
    · have hsqR : (st'.qNum.sum : ℝ) ≠ 0 := Int.cast_ne_zero.2 hsq.ne'
      dsimp only [z, extractColDual]
      simp only [hsq, ↓reduceIte, scaledVec_apply]
      field_simp [hTK_R.ne', hsqR]
    · have hsq0 : st'.qNum.sum = 0 := le_antisymm (not_lt.1 hsq) hsQ_nn
      have hq0 : st'.qNum.getD j.1 0 = 0 := by
        have hsum : ∑ r : Fin c.cols, st'.qNum.getD r.1 0 = 0 := by
          rw [← list_sum_eq_fin_sum st'.qNum hq_len 0]; exact hsq0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun r _ =>
          hq_nn _ (getD_mem_of_lt (hq_len.symm ▸ r.2) 0))).1 hsum j (mem_univ _)
      rw [hq0, hsq0]; simp
  refine ⟨hw_val, hz_val,
    { x_s := x, y_s := y, w := w, z := z, P := Pwt
      hx_s := hx, hy_s := hy, hw := hw_mix, hz := hz_mix
      hP0 := hPwt0, hP1 := hPwt1, hw_br := hw_br, hz_br := hz_br
      bound := fun x'' y'' hx'' hy'' => by
        have hd : (sol.valSum : ℝ) /
            ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) ≤
            (∑ i : Fin c.rows, ((sol.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              ((c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
                c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y)) +
            (∑ j : Fin c.cols, ((sol.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              ((x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
                c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y)) := hdual x'' y'' hx'' hy''
        have hsumI :
            (∑ i : Fin c.rows, ((sol.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              ((c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
                c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y)) =
            Pwt * (c.toGame.payoff₁ w y'' - c.toGame.payoff₁ x'' y -
              c.toGame.payoff₁ x y'' + c.toGame.payoff₁ x y) := by
          have h1 : ∀ i : Fin c.rows,
              ((sol.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                ((c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
                  c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y) =
              Pwt * (w i * (c.toGame.A *ᵥ y'') i) +
                Pwt * (w i * (-c.toGame.payoff₁ x'' y -
                  c.toGame.payoff₁ x y'' + c.toGame.payoff₁ x y)) := fun i => by
            rw [hwtI i]; ring
          have hpw : ∑ i : Fin c.rows, w i * (c.toGame.A *ᵥ y'') i = c.toGame.payoff₁ w y'' := by
            rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct]
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            hw_mix.sum_eq_one, one_mul, hpw]
          ring
        have hsumJ :
            (∑ j : Fin c.cols, ((sol.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              ((x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
                c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y)) =
            (1 - Pwt) * (c.toGame.payoff₂ x'' z - c.toGame.payoff₂ x'' y -
              c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y) := by
          have h1 : ∀ j : Fin c.cols,
              ((sol.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                ((x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
                  c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y) =
              (1 - Pwt) * (z j * (x'' ᵥ* c.toGame.B) j) +
                (1 - Pwt) * (z j * (-c.toGame.payoff₂ x'' y -
                  c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y)) := fun j => by
            rw [hwtJ j]; ring
          have hpz : ∑ j : Fin c.cols, z j * (x'' ᵥ* c.toGame.B) j = c.toGame.payoff₂ x'' z := by
            rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct]
          simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
            hz_mix.sum_eq_one, one_mul, hpz]
          ring
        rw [hsumI, hsumJ] at hd
        linarith }, rfl, rfl, rfl, rfl⟩

/-- Inductive step: `descentStep c s` preserves `DescentInv c hc s`. -/
private lemma descentStep_inv {c : BimatrixCode} (hc : IsNormalizedCode c) {s t : ℕ}
    (hs : 3 ≤ s) {st : DescentState} (hst : DescentInv c hc s t st) :
    DescentInv c hc s (t + 1) (descentStep c s st) := by
  by_cases hst_stop : st.stopped = true
  · have heq : descentStep c s st = st := by dsimp only [descentStep]; simp [hst_stop]
    rw [heq]
    refine
      { hx_len := hst.hx_len, hx_nn := hst.hx_nn, hx_sum := hst.hx_sum
        hy_len := hst.hy_len, hy_nn := hst.hy_nn, hy_sum := hst.hy_sum
        hp_len := hst.hp_len, hp_nn := hst.hp_nn, hp_sum := hst.hp_sum
        hq_len := hst.hq_len, hq_nn := hst.hq_nn, hq_sum := hst.hq_sum
        hprog := fun hf => by rw [hst_stop] at hf; cases hf
        hcert := hst.hcert }
  · have hst_false : st.stopped = false := Bool.eq_false_iff.2 hst_stop
    have hm := hc.rows_pos
    have hn := hc.cols_pos
    have hs0 : 0 < s := by omega
    set L := descentGridL c s
    set E := descentStepE s
    set T := saddleRoundsT c s
    set K := saddleGridK c s
    set P := mkSaddleParam c s L K st.xNum st.yNum
    set sol := solveSaddleInt P T
    set gInt := gridMaxRegretInt c L st.xNum st.yNum
    set S_int := c.clearScale * L * L
    have hL : 0 < L := by dsimp only [L, descentGridL]; positivity
    have hE1 : 1 ≤ E := by dsimp only [E, descentStepE]; omega
    have hT : 0 < T := by dsimp only [T, saddleRoundsT]; positivity
    have hK : 0 < K := by dsimp only [K, saddleGridK]; positivity
    have hP := mkSaddleParam_valid hc (s := s) hL hK hst.hx_len hst.hx_nn hst.hx_sum
      hst.hy_len hst.hy_nn hst.hy_sum
    have hinv : SaddleInv P S_int T sol :=
      solveSaddleInt_inv hP (by simp [P, K, saddleGridK, T])
    have hx_cnt_len : sol.xCount.length = c.rows := by simpa [P] using hinv.hx_len
    have hy_cnt_len : sol.yCount.length = c.cols := by simpa [P] using hinv.hy_len
    by_cases hcond : 4 * (s : ℤ) * (sol.valSum - (T : ℤ) * K * gInt) < -3 * (T : ℤ) * K * S_int
    · -- Non-stopping descent branch
      have heq : descentStep c s st =
          { stopped := false
            xNum := roundStep c.rows L E T st.xNum sol.xCount
            yNum := roundStep c.cols L E T st.yNum sol.yCount
            pNum := st.pNum
            qNum := st.qNum } := by
        dsimp only [descentStep]
        simp only [hst_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · rfl
        · exact (h hcond).elim
      rw [heq]
      obtain ⟨hx'_len, hx'_nn, hx'_sum, hx'_l1⟩ := roundStep_props hm hL hE1 (Int.natCast_pos.2 hT)
        hst.hx_len hst.hx_nn hst.hx_sum hx_cnt_len hinv.hx_nn hinv.hx_sum
      obtain ⟨hy'_len, hy'_nn, hy'_sum, hy'_l1⟩ := roundStep_props hn hL hE1 (Int.natCast_pos.2 hT)
        hst.hy_len hst.hy_nn hst.hy_sum hy_cnt_len hinv.hy_nn hinv.hy_sum
      refine
        { hx_len := hx'_len, hx_nn := hx'_nn, hx_sum := hx'_sum
          hy_len := hy'_len, hy_nn := hy'_nn, hy_sum := hy'_sum
          hp_len := hst.hp_len, hp_nn := hst.hp_nn, hp_sum := hst.hp_sum
          hq_len := hst.hq_len, hq_nn := hst.hq_nn, hq_sum := hst.hq_sum
          hprog := ?_
          hcert := fun h => by cases h }
      intro _ _ _
      obtain ⟨hPrimal, -⟩ := solveSaddleInt_primal_dual hc hs0 hL hst.hx_len hst.hx_nn hst.hx_sum
        hst.hy_len hst.hy_nn hst.hy_sum
      set x := scaledVec (m := c.rows) st.xNum L
      set y := scaledVec (m := c.cols) st.yNum L
      set x' := scaledVec (m := c.rows) sol.xCount T
      set y' := scaledVec (m := c.cols) sol.yCount T
      set xNew := scaledVec (m := c.rows) (roundStep c.rows L E T st.xNum sol.xCount) L
      set yNew := scaledVec (m := c.cols) (roundStep c.cols L E T st.yNum sol.yCount) L
      have hx : IsMixedStrategy x := isMixedStrategy_scaledVec hst.hx_len hst.hx_nn hL hst.hx_sum
      have hy : IsMixedStrategy y := isMixedStrategy_scaledVec hst.hy_len hst.hy_nn hL hst.hy_sum
      have hx' : IsMixedStrategy x' :=
        isMixedStrategy_scaledVec hx_cnt_len hinv.hx_nn (Int.natCast_pos.2 hT) hinv.hx_sum
      have hy' : IsMixedStrategy y' :=
        isMixedStrategy_scaledVec hy_cnt_len hinv.hy_nn (Int.natCast_pos.2 hT) hinv.hy_sum
      have hxNew : IsMixedStrategy xNew := isMixedStrategy_scaledVec hx'_len hx'_nn hL hx'_sum
      have hyNew : IsMixedStrategy yNew := isMixedStrategy_scaledVec hy'_len hy'_nn hL hy'_sum
      have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs0
      have hs3 : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hε_eq : (1 : ℝ) / (E : ℝ) = 1 / (60 * (s : ℝ)) := by
        dsimp only [E, descentStepE]; push_cast; rfl
      have hγ : ((sol.valSum : ℝ) /
            ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
            1 / (4 * (s : ℝ))) - maxRegret c.toGame x y < -(1 / (2 * (s : ℝ))) := by
        have hcondR :
            ((4 * (s : ℤ) * (sol.valSum - (T : ℤ) * K * gInt) : ℤ) : ℝ) <
              ((-3 * (T : ℤ) * K * S_int : ℤ) : ℝ) := by exact_mod_cast hcond
        have hgCast := gridMaxRegretInt_cast hc.wellFormed hL st.xNum st.yNum
        have hTKS : (0 : ℝ) < (T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) := by
          have := BimatrixCode.clearScale_pos c; positivity
        have h4s : (0 : ℝ) < 4 * (s : ℝ) := by positivity
        have hscale : (0 : ℝ) < 4 * (s : ℝ) *
            ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) := mul_pos h4s hTKS
        push_cast at hcondR
        rw [hgCast] at hcondR
        have hlt :
            4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
              (((sol.valSum : ℝ) /
                ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
                1 / (4 * (s : ℝ))) - maxRegret c.toGame x y) <
            4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
              (-(1 / (2 * (s : ℝ)))) := by
          have hl :
              4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
                (((sol.valSum : ℝ) /
                  ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) +
                  1 / (4 * (s : ℝ))) - maxRegret c.toGame x y) =
              4 * (s : ℝ) * ((sol.valSum : ℝ) -
                (T : ℝ) * (K : ℝ) *
                  ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) * maxRegret c.toGame x y)) +
                (T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) := by
            rw [mul_sub, mul_add]
            have h1 :
                4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
                  ((sol.valSum : ℝ) /
                    ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)))) =
                4 * (s : ℝ) * (sol.valSum : ℝ) := by
              rw [mul_assoc, mul_div_cancel₀ _ hTKS.ne']
            have h2 :
                4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
                  (1 / (4 * (s : ℝ))) =
                (T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) := by
              rw [mul_comm (4 * (s : ℝ)), mul_assoc, mul_div_cancel₀ _ h4s.ne', mul_one]
            rw [h1, h2]; ring
          have hr :
              4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
                (-(1 / (2 * (s : ℝ)))) =
              -2 * ((T : ℝ) * (K : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) := by
            field_simp [hsR.ne']; ring
          rw [hl, hr]
          dsimp only [S_int] at hcondR
          push_cast at hcondR
          linarith
        exact lt_of_mul_lt_mul_left hlt hscale.le
      have hdesc := repaired_descent_step_decrease hc.toGame_isNormalized hx hy
        (δ' := 1 / (2 * (s : ℝ))) (ρ := 1 / (12 * (s : ℝ))) (ε := 1 / (E : ℝ))
        (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)
        (by positivity)
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]; linarith)
        (by rw [hε_eq]; positivity)
        (by rw [hε_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
        (by rw [hε_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
        hPrimal hγ
      have hε0 : 0 ≤ (1 : ℝ) / (E : ℝ) := by rw [hε_eq]; positivity
      have hε1 : (1 : ℝ) / (E : ℝ) ≤ 1 := by
        rw [hε_eq, div_le_one (by positivity)]; linarith
      have hmix_x : IsMixedStrategy (mix (1 - 1 / (E : ℝ)) x x') :=
        isMixedStrategy_mix (by linarith) (by linarith) hx hx'
      have hmix_y : IsMixedStrategy (mix (1 - 1 / (E : ℝ)) y y') :=
        isMixedStrategy_mix (by linarith) (by linarith) hy hy'
      have hpert := maxRegret_l1_perturb hc.toGame_isNormalized hmix_x hmix_y hxNew hyNew
      have : (0 : ℝ) < (L : ℝ) := Int.cast_pos.2 hL
      have hpert_val :
          2 * ((2 * (c.rows : ℝ) / (L : ℝ)) + (2 * (c.cols : ℝ) / (L : ℝ))) =
            1 / (500 * (s : ℝ) ^ 2) := by
        dsimp only [L, descentGridL]
        push_cast
        have hmn : (0 : ℝ) < (c.rows : ℝ) + (c.cols : ℝ) := by positivity
        field_simp [hmn.ne', hsR.ne']
        ring
      have hdrop_val : (1 / 2 : ℝ) * (1 / (E : ℝ)) * (1 / (2 * (s : ℝ))) =
          1 / (240 * (s : ℝ) ^ 2) := by
        rw [hε_eq]; field_simp [hsR.ne']; ring
      have hnet : 1 / (480 * (s : ℝ) ^ 2) ≤ 1 / (240 * (s : ℝ) ^ 2) - 1 / (500 * (s : ℝ) ^ 2) := by
        have hs2 : (0 : ℝ) < (s : ℝ) ^ 2 := by positivity
        have h1 : (1 : ℝ) / (240 * (s : ℝ) ^ 2) - 1 / (500 * (s : ℝ) ^ 2) =
            13 / (6000 * (s : ℝ) ^ 2) := by field_simp [hs2.ne']; ring
        rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hold : maxRegret c.toGame x y ≤ 1 - (t : ℝ) / (480 * (s : ℝ) ^ 2) :=
        hst.hprog hst_false
      have hdesc' : maxRegret c.toGame (mix (1 - 1 / (E : ℝ)) x x')
          (mix (1 - 1 / (E : ℝ)) y y') ≤
          maxRegret c.toGame x y - 1 / 2 * (1 / (E : ℝ)) * (1 / (2 * (s : ℝ))) := hdesc
      have hstep_arith :
          (1 - (t : ℝ) / (480 * (s : ℝ) ^ 2)) - 1 / (480 * (s : ℝ) ^ 2) =
            1 - ((t + 1 : ℕ) : ℝ) / (480 * (s : ℝ) ^ 2) := by
        push_cast; field_simp [hsR.ne']; ring
      linarith
    · -- Stopping branch
      have heq : descentStep c s st =
          { stopped := true
            xNum := st.xNum
            yNum := st.yNum
            pNum := sol.uSum.take c.rows
            qNum := sol.uSum.drop c.rows } := by
        dsimp only [descentStep]
        simp only [hst_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs with h
        · exact (hcond h).elim
        · rfl
      rw [heq]
      have hu_len : sol.uSum.length = c.rows + c.cols := by simpa [P] using hinv.hu_len
      have hp_len : (sol.uSum.take c.rows).length = c.rows := by simp [hu_len]
      have hq_len : (sol.uSum.drop c.rows).length = c.cols := by simp [hu_len]
      have hp_nn : ∀ a ∈ sol.uSum.take c.rows, 0 ≤ a :=
        fun a ha => hinv.hu_nn a (List.mem_of_mem_take ha)
      have hq_nn : ∀ a ∈ sol.uSum.drop c.rows, 0 ≤ a :=
        fun a ha => hinv.hu_nn a (List.mem_of_mem_drop ha)
      have hpq_sum : (sol.uSum.take c.rows).sum + (sol.uSum.drop c.rows).sum = (T : ℤ) * K := by
        rw [← List.sum_append, List.take_append_drop]; simpa [P] using hinv.hu_sum
      have hp_nn_sum : 0 ≤ (sol.uSum.take c.rows).sum := by
        rw [list_sum_eq_fin_sum (sol.uSum.take c.rows) hp_len 0]
        exact Finset.sum_nonneg fun i _ => hp_nn _ (getD_mem_of_lt (hp_len.symm ▸ i.2) 0)
      have hq_nn_sum : 0 ≤ (sol.uSum.drop c.rows).sum := by
        rw [list_sum_eq_fin_sum (sol.uSum.drop c.rows) hq_len 0]
        exact Finset.sum_nonneg fun j _ => hq_nn _ (getD_mem_of_lt (hq_len.symm ▸ j.2) 0)
      refine
        { hx_len := hst.hx_len, hx_nn := hst.hx_nn, hx_sum := hst.hx_sum
          hy_len := hst.hy_len, hy_nn := hst.hy_nn, hy_sum := hst.hy_sum
          hp_len := by simp [hu_len]
          hp_nn := hp_nn
          hp_sum := by linarith
          hq_len := by simp [hu_len]
          hq_nn := hq_nn
          hq_sum := by linarith
          hprog := fun h => by cases h
          hcert := fun _ => stopped_stationary_cert hc hs hst.hx_len hst.hx_nn hst.hx_sum
            hst.hy_len hst.hy_nn hst.hy_sum hcond }

/-- Reachable-prefix invariant for the outer rounded descent loop (holds at EVERY `t` for any
normalized code and `s ≥ 3`, providing both termination and polynomial-time state bounds). -/
theorem descent_iter_inv {c : BimatrixCode} (hc : IsNormalizedCode c) {s : ℕ} (hs : 3 ≤ s) :
    ∀ t : ℕ, DescentInv c hc s t ((descentStep c s)^[t] (descentInit c s)) := by
  intro t
  induction t with
  | zero => exact descentInit_inv hc hs
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact descentStep_inv hc hs ih

/-- **Termination and Soundness of `runDescent`** (repaired executable Lemma 1, `main.tex:206–208`):
for every `k : ℕ` and normalized `c : BimatrixCode`, `runDescent k c` stops within
`481 * (k + 3)^2` outer iterations and produces valid integer-scaled primal/dual strategies
certifying `StationaryDualData c.toGame (3 / (4 * (k + 3))) (1 / (12 * (k + 3)))`. -/
theorem runDescent_spec (k : ℕ) {c : BimatrixCode} (hc : IsNormalizedCode c) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let s := k + 3
    let st := runDescent k c
    st.stopped = true ∧
    (ScaledStrat.mk st.xNum (descentGridL c s)).Valid c.rows ∧
    (ScaledStrat.mk st.yNum (descentGridL c s)).Valid c.cols ∧
    (extractRowDual c st).Valid c.rows ∧
    (extractColDual c st).Valid c.cols ∧
    ∃ D : StationaryDualData c.toGame (3 / (4 * (s : ℝ))) (1 / (12 * (s : ℝ))),
      D.x_s = scaledVec st.xNum (descentGridL c s) ∧
      D.y_s = scaledVec st.yNum (descentGridL c s) ∧
      D.w = scaledVec (extractRowDual c st).vec (extractRowDual c st).den ∧
      D.z = scaledVec (extractColDual c st).vec (extractColDual c st).den := by
  intro _ _ s st
  have hnormB : isNormalizedB c = true := (isNormalizedCode_iff_isNormalizedB c).1 hc
  have hst_eq : st = (descentStep c s)^[descentIters s] (descentInit c s) := by
    dsimp only [st, runDescent]; simp [hnormB, s]
  have hinv : DescentInv c hc s (descentIters s) st := by
    rw [hst_eq]; exact descent_iter_inv hc (by omega) (descentIters s)
  have hL : 0 < descentGridL c s := by
    have := hc.rows_pos; dsimp only [descentGridL]; positivity
  have hstop : st.stopped = true := by
    cases h : st.stopped
    · exfalso
      have hprog := hinv.hprog h
      have hx := isMixedStrategy_scaledVec hinv.hx_len hinv.hx_nn hL hinv.hx_sum
      have hy := isMixedStrategy_scaledVec hinv.hy_len hinv.hy_nn hL hinv.hy_sum
      have hnn := maxRegret_nonneg c.toGame hx hy
      have hsR : (0 : ℝ) < (s : ℝ) := by positivity
      have hval : ((descentIters s : ℕ) : ℝ) / (480 * (s : ℝ) ^ 2) = 481 / 480 := by
        dsimp only [descentIters]; push_cast; field_simp [hsR.ne']
      linarith
    · rfl
  obtain ⟨hw_v, hz_v, hD⟩ := hinv.hcert hstop
  exact ⟨hstop, ⟨hinv.hx_len, hinv.hx_nn, hL, hinv.hx_sum⟩,
    ⟨hinv.hy_len, hinv.hy_nn, hL, hinv.hy_sum⟩, hw_v, hz_v, hD⟩

end OuterDescent

end Papers.arxiv_2204_11525
