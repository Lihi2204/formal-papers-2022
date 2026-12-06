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

public import Papers.arxiv_2204_11525.SaddleSolver
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Primal-Dual Bridge for the Integer-Grid Saddle-Point Solver

This module constructs `mkSaddleParam` for a normalized `BimatrixCode` at any integer-grid
strategy profile `(xNum, yNum)` and proves the simultaneous primal-dual soundness theorem
`solveSaddleInt_primal_dual`:

1. `(scaledVec st.xCount T, scaledVec st.yCount T, γ̂ + 1 / (4 * s))` is feasible for
   `PrimalFeasibleOn` on the `(1 / (12 * s))`-active constraint sets of `(x, y)`;
2. for every mixed strategy profile `(x'', y'')`, the averaged dual weights
   `(uSum.take m / (T * K), uSum.drop m / (T * K))` (supported on the active sets) satisfy
   `γ̂ ≤ Φ((x'', y''), (p̄, q̄))`.

## Main definitions

* `Papers.arxiv_2204_11525.mkSaddleParam`: constructs `SaddleParam` for
  `(c, s, L, K, xNum, yNum)`.

## Main results

* `Papers.arxiv_2204_11525.mkSaddleParam_valid`: `SaddleValidParam` certificate.
* `Papers.arxiv_2204_11525.mkSaddleParam_active_iff`: exact equivalence between the Boolean
  active mask and the `(1 / (12 * s))`-active constraint sets.
* `Papers.arxiv_2204_11525.solveSaddleInt_primal_dual`: simultaneous primal feasibility and
  minimax dual lower bound.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Finset Matrix Mathlib.Tactic.Matrix

section Bridge

private lemma getD_append_right_of_eq {α : Type*} (l₁ l₂ : List α) (d : α) {m j : ℕ}
    (hm : l₁.length = m) (hj : j < l₂.length) :
    (l₁ ++ l₂).getD (m + j) d = l₂.getD j d := by
  subst hm
  exact getD_append_right_lt l₁ l₂ d hj

/-- Build `SaddleParam` for a normalized code `c`, precision `s`, grid `L`, dual grid `K`, and
current grid iterate `(xNum, yNum)`. -/
@[nolint defsWithUnderscore]
def mkSaddleParam (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    SaddleParam :=
  let m := c.rows
  let n := c.cols
  let D := c.clearScale
  let S := D * L * L
  let A := clearMatA c
  let B := clearMatB c
  let At := transposeInt m n A
  let Bt := transposeInt m n B
  let Ay := matVecInt m n A yNum
  let By := matVecInt m n B yNum
  let xA := matVecInt n m At xNum
  let xB := matVecInt n m Bt xNum
  let xAy := ListMatrix.dotProduct m xNum Ay
  let xBy := ListMatrix.dotProduct n yNum xB
  let iMax := argmaxIdx Ay
  let jMax := argmaxIdx xB
  let regR := L * Ay.getD iMax 0 - xAy
  let regC := L * xB.getD jMax 0 - xBy
  let gInt := max regR regC
  let activeI := (List.range m).map fun i =>
    decide (12 * (s : ℤ) * gInt - S ≤ 12 * (s : ℤ) * (L * Ay.getD i 0 - xAy))
  let activeJ := (List.range n).map fun j =>
    decide (12 * (s : ℤ) * gInt - S ≤ 12 * (s : ℤ) * (L * xB.getD j 0 - xBy))
  let a0 := if regC ≤ regR then iMax else m + jMax
  { m := m, n := n, A := A, B := B, At := At, L := L, K := K,
    Ay := Ay, By := By, xA := xA, xB := xB, xAy := xAy, xBy := xBy,
    active := activeI ++ activeJ, a0 := a0 }

/-- Equation lemma for `mkSaddleParam`. -/
theorem mkSaddleParam_eq (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    mkSaddleParam c s L K xNum yNum =
      let m := c.rows
      let n := c.cols
      let D := c.clearScale
      let S := D * L * L
      let A := clearMatA c
      let B := clearMatB c
      let At := transposeInt m n A
      let Bt := transposeInt m n B
      let Ay := matVecInt m n A yNum
      let By := matVecInt m n B yNum
      let xA := matVecInt n m At xNum
      let xB := matVecInt n m Bt xNum
      let xAy := ListMatrix.dotProduct m xNum Ay
      let xBy := ListMatrix.dotProduct n yNum xB
      let iMax := argmaxIdx Ay
      let jMax := argmaxIdx xB
      let regR := L * Ay.getD iMax 0 - xAy
      let regC := L * xB.getD jMax 0 - xBy
      let gInt := max regR regC
      let activeI := (List.range m).map fun i =>
        decide (12 * (s : ℤ) * gInt - S ≤ 12 * (s : ℤ) * (L * Ay.getD i 0 - xAy))
      let activeJ := (List.range n).map fun j =>
        decide (12 * (s : ℤ) * gInt - S ≤ 12 * (s : ℤ) * (L * xB.getD j 0 - xBy))
      let a0 := if regC ≤ regR then iMax else m + jMax
      { m := m, n := n, A := A, B := B, At := At, L := L, K := K,
        Ay := Ay, By := By, xA := xA, xB := xB, xAy := xAy, xBy := xBy,
        active := activeI ++ activeJ, a0 := a0 } := by
  rw [mkSaddleParam]

/-- Row count of `mkSaddleParam`. -/
@[simp]
theorem mkSaddleParam_m (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    (mkSaddleParam c s L K xNum yNum).m = c.rows := by
  rw [mkSaddleParam]

/-- Column count of `mkSaddleParam`. -/
@[simp]
theorem mkSaddleParam_n (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    (mkSaddleParam c s L K xNum yNum).n = c.cols := by
  rw [mkSaddleParam]

/-- Grid denominator `L` of `mkSaddleParam`. -/
@[simp]
theorem mkSaddleParam_L (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    (mkSaddleParam c s L K xNum yNum).L = L := by
  rw [mkSaddleParam]

/-- Dual grid denominator `K` of `mkSaddleParam`. -/
@[simp]
theorem mkSaddleParam_K (c : BimatrixCode) (s : ℕ) (L K : ℤ) (xNum yNum : List ℤ) :
    (mkSaddleParam c s L K xNum yNum).K = K := by
  rw [mkSaddleParam]

/-- Integer maximum regret numerator `g_int` at grid iterate `(xNum, yNum)` over `D * L^2`. -/
@[nolint defsWithUnderscore]
def gridMaxRegretInt (c : BimatrixCode) (L : ℤ) (xNum yNum : List ℤ) : ℤ :=
  let Ay := matVecInt c.rows c.cols (clearMatA c) yNum
  let xB := matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum
  let xAy := ListMatrix.dotProduct c.rows xNum Ay
  let xBy := ListMatrix.dotProduct c.cols yNum xB
  max (L * maxListInt Ay - xAy) (L * maxListInt xB - xBy)

/-- Equation lemma for `gridMaxRegretInt`. -/
theorem gridMaxRegretInt_eq (c : BimatrixCode) (L : ℤ) (xNum yNum : List ℤ) :
    gridMaxRegretInt c L xNum yNum =
      let Ay := matVecInt c.rows c.cols (clearMatA c) yNum
      let xB := matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum
      let xAy := ListMatrix.dotProduct c.rows xNum Ay
      let xBy := ListMatrix.dotProduct c.cols yNum xB
      max (L * maxListInt Ay - xAy) (L * maxListInt xB - xBy) := by
  rw [gridMaxRegretInt]

/-- Real cast of `gridMaxRegretInt c L xNum yNum` equals `D * L^2 * maxRegret c.toGame x y`. -/
theorem gridMaxRegretInt_cast {c : BimatrixCode} (hc : c.WellFormed)
    {L : ℤ} (hL : 0 < L) (xNum yNum : List ℤ) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.1⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.2.1⟩⟩
    ((gridMaxRegretInt c L xNum yNum : ℤ) : ℝ) =
      (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) *
        maxRegret c.toGame (scaledVec xNum L) (scaledVec yNum L) := by
  have : Nonempty (Fin c.rows) := ⟨⟨0, hc.1⟩⟩
  have : Nonempty (Fin c.cols) := ⟨⟨0, hc.2.1⟩⟩
  have hS : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) := by
    have hD := BimatrixCode.clearScale_pos c; positivity
  have hAy_max := maxListInt_clearMatA_cast hc yNum hL
  have hxB_max := maxListInt_transposeB_cast hc xNum hL
  have hxAy := matBilinInt_clearMatA_cast hc xNum yNum hL.ne' hL.ne'
  have hxBy := matBilinInt_transposeB_cast hc xNum yNum hL.ne' hL.ne'
  rw [matBilinInt_eq] at hxAy hxBy
  dsimp only [gridMaxRegretInt]
  rw [Int.cast_max, Int.cast_sub, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    hAy_max, hxB_max, hxAy, hxBy, maxRegret_eq, rowRegret_eq, colRegret_eq,
    mul_max_of_nonneg _ _ hS.le]
  congr 1 <;> ring

/-- Real cast of `saddlePhi` for `mkSaddleParam` matches the exact primal-dual bilinear payoff
multiplied by `S = D * L^2`. -/
theorem mkSaddleParam_phi_cast {c : BimatrixCode} (hc : IsNormalizedCode c) (s : ℕ)
    {L K : ℤ} (hL : 0 < L) {xNum yNum : List ℤ}
    (k : Fin c.rows) (l : Fin c.cols) :
    let P := mkSaddleParam c s L K xNum yNum
    let S : ℝ := (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)
    let x := scaledVec (m := c.rows) xNum L
    let y := scaledVec (m := c.cols) yNum L
    (∀ i : Fin c.rows,
      ((saddlePhi P k.1 l.1 i.1 : ℤ) : ℝ) =
        S * (c.toGame.A i l - (x ᵥ* c.toGame.A) l - (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y)) ∧
    (∀ j : Fin c.cols,
      ((saddlePhi P k.1 l.1 (c.rows + j.1) : ℤ) : ℝ) =
        S * (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
          (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y)) := by
  intro P S x y
  have hLne : L ≠ 0 := hL.ne'
  constructor
  · intro i
    dsimp only [P, mkSaddleParam]
    rw [saddlePhi_eq]
    simp only [i.2, ↓reduceIte]
    push_cast
    rw [rowEntry_clearMatA_cast hc.wellFormed i l,
      matVecInt_transposeA_cast hc.wellFormed xNum hLne l,
      matVecInt_clearMatA_cast hc.wellFormed yNum hLne k]
    have hxy := matBilinInt_clearMatA_cast hc.wellFormed xNum yNum hLne hLne
    rw [matBilinInt_eq] at hxy
    rw [hxy]
    dsimp only [S, x, y]
    ring
  · intro j
    dsimp only [P, mkSaddleParam]
    have hnot : ¬ (c.rows + j.1 < c.rows) := by omega
    rw [saddlePhi_eq]
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
    push_cast
    rw [rowEntry_clearMatB_cast hc.wellFormed k j,
      matVecInt_clearMatB_cast hc.wellFormed yNum hLne k,
      matVecInt_transposeB_cast hc.wellFormed xNum hLne l]
    have hxy := matBilinInt_transposeB_cast hc.wellFormed xNum yNum hLne hLne
    rw [matBilinInt_eq] at hxy
    rw [hxy]
    dsimp only [S, x, y]
    ring

/-- `mkSaddleParam` satisfies `SaddleValidParam` for any normalized code and valid grid iterate. -/
theorem mkSaddleParam_valid {c : BimatrixCode} (hc : IsNormalizedCode c) {s : ℕ}
    {L K : ℤ} (hL : 0 < L) (hK : 0 < K) {xNum yNum : List ℤ}
    (hx_len : xNum.length = c.rows) (hx_nn : ∀ a ∈ xNum, 0 ≤ a) (hx_sum : xNum.sum = L)
    (hy_len : yNum.length = c.cols) (hy_nn : ∀ a ∈ yNum, 0 ≤ a) (hy_sum : yNum.sum = L) :
    SaddleValidParam (mkSaddleParam c s L K xNum yNum) (c.clearScale * L * L) := by
  have hx := isMixedStrategy_scaledVec hx_len hx_nn hL hx_sum
  have hy := isMixedStrategy_scaledVec hy_len hy_nn hL hy_sum
  have hG := hc.toGame_isNormalized
  have hD : 0 < c.clearScale := BimatrixCode.clearScale_pos c
  have hS : 0 < c.clearScale * L * L := by positivity
  set P := mkSaddleParam c s L K xNum yNum
  have hAy_len : (matVecInt c.rows c.cols (clearMatA c) yNum).length = c.rows :=
    length_matVecInt _ _ _ _
  have hxB_len :
      (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum).length = c.cols :=
    length_matVecInt _ _ _ _
  have hiMax : argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum) < c.rows := by
    have h := argmaxIdx_lt (by rw [hAy_len]; exact hc.rows_pos); omega
  have hjMax :
      argmaxIdx (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum) <
        c.cols := by
    have h := argmaxIdx_lt (by rw [hxB_len]; exact hc.cols_pos); omega
  refine
    { hm := hc.rows_pos
      hn := hc.cols_pos
      hL := hL
      hK := hK
      hS := hS
      hAt := fun i hi l hl => rowEntry_transposeInt (clearMatA c) hi hl
      hPhi := fun k hk l hl a ha => ?_
      hActiveLen := by simp [P, mkSaddleParam]
      ha0_lt := by
        dsimp only [P, mkSaddleParam]
        split_ifs <;> omega
      ha0_act := ?_ }
  · obtain ⟨hPhiI, hPhiJ⟩ := mkSaddleParam_phi_cast hc s hL (K := K) (xNum := xNum) (yNum := yNum)
      ⟨k, hk⟩ ⟨l, hl⟩
    have hSpos : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) := by positivity
    have hbound : |(saddlePhi P k l a : ℝ)| ≤ 2 * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) := by
      by_cases ham : a < c.rows
      · rw [hPhiI ⟨a, ham⟩, abs_mul, abs_of_pos hSpos]
        have h1 := hG.A_nonneg ⟨a, ham⟩ ⟨l, hl⟩
        have h2 := hG.A_le_one ⟨a, ham⟩ ⟨l, hl⟩
        have h3 : 0 ≤ (scaledVec (m := c.rows) xNum L ᵥ* c.toGame.A) ⟨l, hl⟩ := by
          change 0 ≤ scaledVec (m := c.rows) xNum L ⬝ᵥ fun i => c.toGame.A i ⟨l, hl⟩
          exact dotProduct_ge_of_forall_ge hx fun i => hG.A_nonneg i ⟨l, hl⟩
        have h4 : (scaledVec (m := c.rows) xNum L ᵥ* c.toGame.A) ⟨l, hl⟩ ≤ 1 := by
          change scaledVec (m := c.rows) xNum L ⬝ᵥ (fun i => c.toGame.A i ⟨l, hl⟩) ≤ 1
          exact hx.dotProduct_le_of_forall_le fun i => hG.A_le_one i ⟨l, hl⟩
        have h5 := mulVec_A_nonneg hG hy ⟨k, hk⟩
        have h6 := mulVec_A_le_one hG hy ⟨k, hk⟩
        have h7 := payoff₁_nonneg hG hx hy
        have h8 := payoff₁_le_one hG hx hy
        have habs : |c.toGame.A ⟨a, ham⟩ ⟨l, hl⟩ -
            (scaledVec (m := c.rows) xNum L ᵥ* c.toGame.A) ⟨l, hl⟩ -
            (c.toGame.A *ᵥ scaledVec (m := c.cols) yNum L) ⟨k, hk⟩ +
            c.toGame.payoff₁ (scaledVec xNum L) (scaledVec yNum L)| ≤ 2 :=
          abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
      · have hj : a - c.rows < c.cols := by dsimp only [P, mkSaddleParam] at ha; omega
        have heq : a = c.rows + (a - c.rows) := by omega
        rw [heq, hPhiJ ⟨a - c.rows, hj⟩, abs_mul, abs_of_pos hSpos]
        have h1 := hG.B_nonneg ⟨k, hk⟩ ⟨a - c.rows, hj⟩
        have h2 := hG.B_le_one ⟨k, hk⟩ ⟨a - c.rows, hj⟩
        have h3 : 0 ≤ (c.toGame.B *ᵥ scaledVec (m := c.cols) yNum L) ⟨k, hk⟩ := by
          change 0 ≤ (fun j => c.toGame.B ⟨k, hk⟩ j) ⬝ᵥ scaledVec (m := c.cols) yNum L
          rw [dotProduct_comm]
          exact dotProduct_ge_of_forall_ge hy fun j => hG.B_nonneg ⟨k, hk⟩ j
        have h4 : (c.toGame.B *ᵥ scaledVec (m := c.cols) yNum L) ⟨k, hk⟩ ≤ 1 := by
          change (fun j => c.toGame.B ⟨k, hk⟩ j) ⬝ᵥ scaledVec (m := c.cols) yNum L ≤ 1
          rw [dotProduct_comm]
          exact hy.dotProduct_le_of_forall_le fun j => hG.B_le_one ⟨k, hk⟩ j
        have h5 := vecMul_B_nonneg hG hx ⟨l, hl⟩
        have h6 := vecMul_B_le_one hG hx ⟨l, hl⟩
        have h7 := payoff₂_nonneg hG hx hy
        have h8 := payoff₂_le_one hG hx hy
        have habs : |c.toGame.B ⟨k, hk⟩ ⟨a - c.rows, hj⟩ -
            (c.toGame.B *ᵥ scaledVec (m := c.cols) yNum L) ⟨k, hk⟩ -
            (scaledVec (m := c.rows) xNum L ᵥ* c.toGame.B) ⟨l, hl⟩ +
            c.toGame.payoff₂ (scaledVec xNum L) (scaledVec yNum L)| ≤ 2 :=
          abs_le.2 ⟨by linarith, by linarith⟩
        nlinarith
    have hcast : ((|saddlePhi P k l a| : ℤ) : ℝ) ≤ ((2 * (c.clearScale * L * L) : ℤ) : ℝ) := by
      push_cast; exact hbound
    exact_mod_cast hcast
  · dsimp only [P, mkSaddleParam]
    split_ifs with hrc
    · rw [getD_append_left_lt _ _ false (by simp [hiMax]), getD_map_range _ _ false hiMax,
        decide_eq_true_eq, max_eq_left hrc]
      linarith
    · push Not at hrc
      rw [getD_append_right_of_eq _ _ false (by simp) (by simp [hjMax]),
        getD_map_range _ _ false hjMax, decide_eq_true_eq, max_eq_right hrc.le]
      linarith

/-- Characterization of active indices in `mkSaddleParam`: row `i` (resp. col `j`) is active iff
it lies in the `(1 / (12 * s))`-active constraint set of `(scaledVec xNum L, scaledVec yNum L)`. -/
theorem mkSaddleParam_active_iff {c : BimatrixCode} (hc : IsNormalizedCode c) {s : ℕ} (hs : 0 < s)
    {L K : ℤ} (hL : 0 < L) {xNum yNum : List ℤ} :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let P := mkSaddleParam c s L K xNum yNum
    let x := scaledVec (m := c.rows) xNum L
    let y := scaledVec (m := c.cols) yNum L
    let ρ : ℝ := 1 / (12 * (s : ℝ))
    (∀ i : Fin c.rows,
      P.active.getD i.1 false = true ↔
        maxRegret c.toGame x y - ρ ≤ (c.toGame.A *ᵥ y) i - c.toGame.payoff₁ x y) ∧
    (∀ j : Fin c.cols,
      P.active.getD (c.rows + j.1) false = true ↔
        maxRegret c.toGame x y - ρ ≤ (x ᵥ* c.toGame.B) j - c.toGame.payoff₂ x y) := by
  intro _ _ P x y ρ
  have hS : (0 : ℝ) < (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ) := by
    have hD := BimatrixCode.clearScale_pos c; positivity
  have hsR : (0 : ℝ) < 12 * (s : ℝ) := by positivity
  have hscale : (0 : ℝ) < 12 * (s : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)) :=
    mul_pos hsR hS
  have hgInt := gridMaxRegretInt_cast hc.wellFormed hL xNum yNum
  have hxAy := matBilinInt_clearMatA_cast hc.wellFormed xNum yNum hL.ne' hL.ne'
  have hxBy := matBilinInt_transposeB_cast hc.wellFormed xNum yNum hL.ne' hL.ne'
  rw [matBilinInt_eq] at hxAy hxBy
  have hLHS_cast :
      ((12 * (s : ℤ) * gridMaxRegretInt c L xNum yNum - c.clearScale * L * L : ℤ) : ℝ) =
        (12 * (s : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
          (maxRegret c.toGame x y - ρ) := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, hgInt]
    dsimp only [x, y, ρ]
    field_simp [hsR.ne']
  constructor
  · intro i
    dsimp only [P, mkSaddleParam]
    rw [getD_append_left_lt _ _ false (by simp [i.2]), getD_map_range _ _ false i.2,
      decide_eq_true_eq]
    have hR : ((12 * (s : ℤ) * (L * (matVecInt c.rows c.cols (clearMatA c) yNum).getD i.1 0 -
          ListMatrix.dotProduct c.rows xNum
            (matVecInt c.rows c.cols (clearMatA c) yNum)) : ℤ) : ℝ) =
        (12 * (s : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
          ((c.toGame.A *ᵥ y) i - c.toGame.payoff₁ x y) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub,
        Int.cast_mul, matVecInt_clearMatA_cast hc.wellFormed yNum hL.ne' i, hxAy]
      dsimp only [x, y]; ring
    have hg_eq :
        max (L * (matVecInt c.rows c.cols (clearMatA c) yNum).getD
            (argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum)) 0 -
          ListMatrix.dotProduct c.rows xNum (matVecInt c.rows c.cols (clearMatA c) yNum))
          (L * (matVecInt c.cols c.rows
              (transposeInt c.rows c.cols (clearMatB c)) xNum).getD
            (argmaxIdx (matVecInt c.cols c.rows
              (transposeInt c.rows c.cols (clearMatB c)) xNum)) 0 -
          ListMatrix.dotProduct c.cols yNum
            (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum)) =
        gridMaxRegretInt c L xNum yNum := by
      simp only [gridMaxRegretInt, maxListInt_eq]
    rw [hg_eq, ← @Int.cast_le ℝ, hLHS_cast, hR]
    exact mul_le_mul_iff_right₀ hscale
  · intro j
    dsimp only [P, mkSaddleParam]
    rw [getD_append_right_of_eq _ _ false (by simp) (by simp [j.2]),
      getD_map_range _ _ false j.2, decide_eq_true_eq]
    have hR : ((12 * (s : ℤ) * (L *
          (matVecInt c.cols c.rows
            (transposeInt c.rows c.cols (clearMatB c)) xNum).getD j.1 0 -
          ListMatrix.dotProduct c.cols yNum
            (matVecInt c.cols c.rows
              (transposeInt c.rows c.cols (clearMatB c)) xNum)) : ℤ) : ℝ) =
        (12 * (s : ℝ) * ((c.clearScale : ℝ) * (L : ℝ) * (L : ℝ))) *
          ((x ᵥ* c.toGame.B) j - c.toGame.payoff₂ x y) := by
      rw [Int.cast_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_sub,
        Int.cast_mul, matVecInt_transposeB_cast hc.wellFormed xNum hL.ne' j, hxBy]
      dsimp only [x, y]; ring
    have hg_eq :
        max (L * (matVecInt c.rows c.cols (clearMatA c) yNum).getD
            (argmaxIdx (matVecInt c.rows c.cols (clearMatA c) yNum)) 0 -
          ListMatrix.dotProduct c.rows xNum (matVecInt c.rows c.cols (clearMatA c) yNum))
          (L * (matVecInt c.cols c.rows
              (transposeInt c.rows c.cols (clearMatB c)) xNum).getD
            (argmaxIdx (matVecInt c.cols c.rows
              (transposeInt c.rows c.cols (clearMatB c)) xNum)) 0 -
          ListMatrix.dotProduct c.cols yNum
            (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatB c)) xNum)) =
        gridMaxRegretInt c L xNum yNum := by
      simp only [gridMaxRegretInt, maxListInt_eq]
    rw [hg_eq, ← @Int.cast_le ℝ, hLHS_cast, hR]
    exact mul_le_mul_iff_right₀ hscale

/-- **Primal-Dual Soundness of `solveSaddleInt`**:
For any normalized code `c`, precision `s > 0`, grid `L > 0`, valid grid iterate `(xNum, yNum)`,
`T = 512 * (m + n) * s^2`, and `K = 2 * (m + n) * T`, the output `st = solveSaddleInt P T`
simultaneously certifies:
1. `(scaledVec st.xCount T, scaledVec st.yCount T, γ̂ + 1 / (4 * s))` is `PrimalFeasibleOn` the
   `(1 / (12 * s))`-active sets of `(x, y)`, where `γ̂ = st.valSum / (T * K * D * L^2)`;
2. for every mixed strategy profile `(x'', y'')`, the averaged dual weights
   `p̄ = uSum.take m / (T * K)` and `q̄ = uSum.drop m / (T * K)` (supported on the active sets)
   satisfy the minimax dual lower bound `γ̂ ≤ Φ((x'', y''), (p̄, q̄))`. -/
theorem solveSaddleInt_primal_dual {c : BimatrixCode} (hc : IsNormalizedCode c)
    {s : ℕ} (hs : 0 < s) {L : ℤ} (hL : 0 < L) {xNum yNum : List ℤ}
    (hx_len : xNum.length = c.rows) (hx_nn : ∀ a ∈ xNum, 0 ≤ a) (hx_sum : xNum.sum = L)
    (hy_len : yNum.length = c.cols) (hy_nn : ∀ a ∈ yNum, 0 ≤ a) (hy_sum : yNum.sum = L) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let T : ℕ := 512 * (c.rows + c.cols) * s ^ 2
    let K : ℤ := 2 * ((c.rows + c.cols : ℕ) : ℤ) * (T : ℤ)
    let P := mkSaddleParam c s L K xNum yNum
    let st := solveSaddleInt P T
    let S : ℝ := (c.clearScale : ℝ) * (L : ℝ) * (L : ℝ)
    let γHat : ℝ := (st.valSum : ℝ) / ((T : ℝ) * (K : ℝ) * S)
    let x := scaledVec (m := c.rows) xNum L
    let y := scaledVec (m := c.cols) yNum L
    let ρ : ℝ := 1 / (12 * (s : ℝ))
    PrimalFeasibleOn c.toGame x y
      {i | maxRegret c.toGame x y - ρ ≤ (c.toGame.A *ᵥ y) i - c.toGame.payoff₁ x y}
      {j | maxRegret c.toGame x y - ρ ≤ (x ᵥ* c.toGame.B) j - c.toGame.payoff₂ x y}
      (scaledVec st.xCount T) (scaledVec st.yCount T) (γHat + 1 / (4 * (s : ℝ))) ∧
    (∀ x'' y'', IsMixedStrategy x'' → IsMixedStrategy y'' →
      γHat ≤
        (∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
          ((c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
            c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y)) +
        (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
          ((x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
            c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y))) := by
  intro _ _ T K P st S γHat x y ρ
  have hm := hc.rows_pos
  have hn := hc.cols_pos
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hP := mkSaddleParam_valid hc (s := s) hL hK_pos hx_len hx_nn hx_sum hy_len hy_nn hy_sum
  have hinv := solveSaddleInt_inv hP (T := T) rfl
  have hreg := solveSaddleInt_regret_bound hP (s := s) (T := T) rfl rfl
  have hS_pos : 0 < S := by have := BimatrixCode.clearScale_pos c; dsimp only [S]; positivity
  have hT_R : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT_pos
  have hK_R : (0 : ℝ) < (K : ℝ) := Int.cast_pos.2 hK_pos
  have hTKS_pos : 0 < (T : ℝ) * (K : ℝ) * S := by positivity
  have hs_R : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hs
  have hx' : IsMixedStrategy (scaledVec (m := c.rows) st.xCount T) :=
    isMixedStrategy_scaledVec hinv.hx_len hinv.hx_nn (Int.natCast_pos.2 hT_pos) hinv.hx_sum
  have hy' : IsMixedStrategy (scaledVec (m := c.cols) st.yCount T) :=
    isMixedStrategy_scaledVec hinv.hy_len hinv.hy_nn (Int.natCast_pos.2 hT_pos) hinv.hy_sum
  obtain ⟨hActI, hActJ⟩ := mkSaddleParam_active_iff hc hs hL (K := K) (xNum := xNum) (yNum := yNum)
  constructor
  · refine primalFeasibleOn_iff.2 ⟨hx', hy', fun i hi => ?_, fun j hj => ?_⟩
    · have hact : P.active.getD i.1 false = true := (hActI i).2 hi
      have hR := hinv.hR_exact i.1 (by dsimp only [P, mkSaddleParam]; omega) hact
      have hRb : 4 * (s : ℝ) * (st.R.getD i.1 0 : ℝ) ≤ (T : ℝ) * (K : ℝ) * S := by
        have h := hreg i.1 (by dsimp only [P, mkSaddleParam]; omega)
        have h' : ((4 * (s : ℤ) * st.R.getD i.1 0 : ℤ) : ℝ) ≤
            (((T : ℤ) * K * (c.clearScale * L * L) : ℤ) : ℝ) := by exact_mod_cast h
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, S] using h'
      have hphi_cast : ((saddlePhiCount P T st.xCount st.yCount i.1 : ℤ) : ℝ) =
          (T : ℝ) * S * ((c.toGame.A *ᵥ scaledVec st.yCount T) i -
            c.toGame.payoff₁ x (scaledVec st.yCount T) -
            c.toGame.payoff₁ (scaledVec st.xCount T) y + c.toGame.payoff₁ x y) := by
        dsimp only [P, mkSaddleParam]
        rw [saddlePhiCount_eq]
        simp only [i.2, ↓reduceIte]
        push_cast
        have h1 : ((ListMatrix.dotProduct c.cols ((clearMatA c).getD i.1 []) st.yCount : ℤ) : ℝ) =
            (c.clearScale : ℝ) * (T : ℝ) * (c.toGame.A *ᵥ scaledVec st.yCount T) i := by
          have hmv := matVecInt_clearMatA_cast hc.wellFormed st.yCount
            (Int.ofNat_ne_zero.2 hT_pos.ne') i
          rw [matVecInt_eq, getD_map_range _ _ 0 i.2] at hmv
          simpa only [Int.cast_natCast] using hmv
        have h2 : ((ListMatrix.dotProduct c.cols st.yCount
            (matVecInt c.cols c.rows (transposeInt c.rows c.cols (clearMatA c)) xNum) : ℤ) : ℝ) =
            (c.clearScale : ℝ) * (L : ℝ) * (T : ℝ) *
              c.toGame.payoff₁ x (scaledVec st.yCount T) := by
          rw [dotProduct_eq_fin_sum]; push_cast
          rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct_mulVec, dotProduct_comm, dotProduct,
            mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [matVecInt_transposeA_cast hc.wellFormed xNum hL.ne' l, scaledVec_apply]
          dsimp only [x]; push_cast; field_simp [hT_R.ne']
        have h3 := matBilinInt_clearMatA_cast hc.wellFormed st.xCount yNum
          (Int.ofNat_ne_zero.2 hT_pos.ne') hL.ne'
        rw [matBilinInt_eq] at h3
        have h4 := matBilinInt_clearMatA_cast hc.wellFormed xNum yNum hL.ne' hL.ne'
        rw [matBilinInt_eq] at h4
        rw [h1, h2, h3, h4]
        dsimp only [S, x, y]; push_cast; ring
      have hR_cast : (st.R.getD i.1 0 : ℝ) =
          (K : ℝ) * ((saddlePhiCount P T st.xCount st.yCount i.1 : ℤ) : ℝ) - (st.valSum : ℝ) := by
        exact_mod_cast hR
      rw [hR_cast, hphi_cast] at hRb
      have hmul_eq :
          4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) *
            (((c.toGame.A *ᵥ scaledVec st.yCount T) i -
              c.toGame.payoff₁ x (scaledVec st.yCount T) -
              c.toGame.payoff₁ (scaledVec st.xCount T) y + c.toGame.payoff₁ x y) - γHat) =
          4 * (s : ℝ) * ((K : ℝ) * ((T : ℝ) * S *
            ((c.toGame.A *ᵥ scaledVec st.yCount T) i -
              c.toGame.payoff₁ x (scaledVec st.yCount T) -
              c.toGame.payoff₁ (scaledVec st.xCount T) y + c.toGame.payoff₁ x y)) -
            (st.valSum : ℝ)) := by
        dsimp only [γHat]; field_simp [hTKS_pos.ne']
      have hpos : (0 : ℝ) < 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) := by positivity
      have hle : 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) *
          (((c.toGame.A *ᵥ scaledVec st.yCount T) i -
            c.toGame.payoff₁ x (scaledVec st.yCount T) -
            c.toGame.payoff₁ (scaledVec st.xCount T) y + c.toGame.payoff₁ x y) - γHat) ≤
          4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) * (1 / (4 * (s : ℝ))) := by
        rw [hmul_eq]
        have hrhs : 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) * (1 / (4 * (s : ℝ))) =
            (T : ℝ) * (K : ℝ) * S := by field_simp [hs_R.ne']
        rw [hrhs]; exact hRb
      have := le_of_mul_le_mul_left hle hpos
      linarith
    · have hact : P.active.getD (c.rows + j.1) false = true := (hActJ j).2 hj
      have hR := hinv.hR_exact (c.rows + j.1) (by dsimp only [P, mkSaddleParam]; omega) hact
      have hRb : 4 * (s : ℝ) * (st.R.getD (c.rows + j.1) 0 : ℝ) ≤ (T : ℝ) * (K : ℝ) * S := by
        have h := hreg (c.rows + j.1) (by dsimp only [P, mkSaddleParam]; omega)
        have h' : ((4 * (s : ℤ) * st.R.getD (c.rows + j.1) 0 : ℤ) : ℝ) ≤
            (((T : ℤ) * K * (c.clearScale * L * L) : ℤ) : ℝ) := by exact_mod_cast h
        simpa only [Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, S] using h'
      have hphi_cast : ((saddlePhiCount P T st.xCount st.yCount (c.rows + j.1) : ℤ) : ℝ) =
          (T : ℝ) * S * ((scaledVec st.xCount T ᵥ* c.toGame.B) j -
            c.toGame.payoff₂ (scaledVec st.xCount T) y -
            c.toGame.payoff₂ x (scaledVec st.yCount T) + c.toGame.payoff₂ x y) := by
        dsimp only [P, mkSaddleParam]
        have hnot : ¬ (c.rows + j.1 < c.rows) := by omega
        rw [saddlePhiCount_eq]
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        push_cast
        have h1 : ((ListMatrix.dotProduct c.rows st.xCount
            ((List.range c.rows).map fun k => rowEntry (clearMatB c) k j.1) : ℤ) : ℝ) =
            (c.clearScale : ℝ) * (T : ℝ) * (scaledVec st.xCount T ᵥ* c.toGame.B) j := by
          rw [dotProduct_eq_fin_sum]; push_cast
          rw [vecMul, dotProduct, mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [getD_map_range _ _ 0 k.2, rowEntry_clearMatB_cast hc.wellFormed k j, scaledVec_apply]
          push_cast; field_simp [hT_R.ne']
        have h2 : ((ListMatrix.dotProduct c.rows st.xCount
            (matVecInt c.rows c.cols (clearMatB c) yNum) : ℤ) : ℝ) =
            (c.clearScale : ℝ) * (L : ℝ) * (T : ℝ) *
              c.toGame.payoff₂ (scaledVec st.xCount T) y := by
          rw [dotProduct_eq_fin_sum]; push_cast
          rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct_comm, ← dotProduct_mulVec, dotProduct,
            mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [matVecInt_clearMatB_cast hc.wellFormed yNum hL.ne' k, scaledVec_apply]
          dsimp only [y]; push_cast; field_simp [hT_R.ne']
        have h3 := matBilinInt_transposeB_cast hc.wellFormed xNum st.yCount
          hL.ne' (Int.ofNat_ne_zero.2 hT_pos.ne')
        rw [matBilinInt_eq] at h3
        have h4 := matBilinInt_transposeB_cast hc.wellFormed xNum yNum hL.ne' hL.ne'
        rw [matBilinInt_eq] at h4
        rw [h1, h2, h3, h4]
        dsimp only [S, x, y]; push_cast; ring
      have hR_cast : (st.R.getD (c.rows + j.1) 0 : ℝ) =
          (K : ℝ) * ((saddlePhiCount P T st.xCount st.yCount (c.rows + j.1) : ℤ) : ℝ) -
            (st.valSum : ℝ) := by
        exact_mod_cast hR
      rw [hR_cast, hphi_cast] at hRb
      have hmul_eq :
          4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) *
            (((scaledVec st.xCount T ᵥ* c.toGame.B) j -
              c.toGame.payoff₂ (scaledVec st.xCount T) y -
              c.toGame.payoff₂ x (scaledVec st.yCount T) + c.toGame.payoff₂ x y) - γHat) =
          4 * (s : ℝ) * ((K : ℝ) * ((T : ℝ) * S *
            ((scaledVec st.xCount T ᵥ* c.toGame.B) j -
              c.toGame.payoff₂ (scaledVec st.xCount T) y -
              c.toGame.payoff₂ x (scaledVec st.yCount T) + c.toGame.payoff₂ x y)) -
            (st.valSum : ℝ)) := by
        dsimp only [γHat]; field_simp [hTKS_pos.ne']
      have hpos : (0 : ℝ) < 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) := by positivity
      have hle : 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) *
          (((scaledVec st.xCount T ᵥ* c.toGame.B) j -
            c.toGame.payoff₂ (scaledVec st.xCount T) y -
            c.toGame.payoff₂ x (scaledVec st.yCount T) + c.toGame.payoff₂ x y) - γHat) ≤
          4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) * (1 / (4 * (s : ℝ))) := by
        rw [hmul_eq]
        have hrhs : 4 * (s : ℝ) * ((T : ℝ) * (K : ℝ) * S) * (1 / (4 * (s : ℝ))) =
            (T : ℝ) * (K : ℝ) * S := by field_simp [hs_R.ne']
        rw [hrhs]; exact hRb
      have := le_of_mul_le_mul_left hle hpos
      linarith
  · intro x'' y'' hx'' hy''
    have hpure : ∀ (k : Fin c.rows) (l : Fin c.cols),
        γHat ≤
          (∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
              (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y)) +
          (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
              (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y)) := by
      intro k l
      have hd := hinv.hdual k.1 k.2 l.1 l.2
      have hdR : (st.valSum : ℝ) ≤
          (((List.range (c.rows + c.cols)).map fun a =>
            st.uSum.getD a 0 * saddlePhi P k.1 l.1 a).sum : ℝ) := by
        exact_mod_cast hd
      rw [List.range_add, List.map_append, List.sum_append, List.map_map,
        List.sum_map_range, List.sum_map_range] at hdR
      simp only [Function.comp_def] at hdR
      push_cast at hdR
      obtain ⟨hPhiI, hPhiJ⟩ := mkSaddleParam_phi_cast hc s hL (K := K) (xNum := xNum)
        (yNum := yNum) k l
      have hrewI :
          (∑ i : Fin c.rows, (st.uSum.getD i.1 0 : ℝ) * (saddlePhi P k.1 l.1 i.1 : ℝ)) =
            (T : ℝ) * (K : ℝ) * S *
              ∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                  (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hPhiI i]
        dsimp only [S, x, y]
        field_simp [hT_R.ne', hK_R.ne']
      have hrewJ :
          (∑ j : Fin c.cols,
            (st.uSum.getD (c.rows + j.1) 0 : ℝ) *
              (saddlePhi P k.1 l.1 (c.rows + j.1) : ℝ)) =
            (T : ℝ) * (K : ℝ) * S *
              ∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                  (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hPhiJ j]
        dsimp only [S, x, y]
        field_simp [hT_R.ne', hK_R.ne']
      rw [hrewI, hrewJ, ← mul_add] at hdR
      dsimp only [γHat]
      exact (div_le_iff₀ hTKS_pos).2 (by linarith)
    have havg :
        ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * γHat ≤
        ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
          ((∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
              (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y)) +
          (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
              (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y))) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hpure k l) (mul_nonneg (hx''.nonneg k) (hy''.nonneg l))
    have hlhs : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * γHat = γHat := by
      calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * γHat
          = ∑ k : Fin c.rows, x'' k * ((∑ l : Fin c.cols, y'' l) * γHat) :=
            Finset.sum_congr rfl fun k _ => by
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
        _ = (∑ k : Fin c.rows, x'' k) * γHat := by
            rw [hy''.sum_eq_one, one_mul, ← Finset.sum_mul]
        _ = γHat := by rw [hx''.sum_eq_one, one_mul]
    have hbilinI : ∀ i : Fin c.rows,
        ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
          (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
            (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y) =
        (c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
          c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y := by
      intro i
      have hA : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.A i l =
          (c.toGame.A *ᵥ y'') i := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.A i l
            = (∑ k : Fin c.rows, x'' k) * ∑ l : Fin c.cols, c.toGame.A i l * y'' l := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = (c.toGame.A *ᵥ y'') i := by rw [hx''.sum_eq_one, one_mul]; rfl
      have hxA : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (x ᵥ* c.toGame.A) l =
          c.toGame.payoff₁ x y'' := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (x ᵥ* c.toGame.A) l
            = (∑ k : Fin c.rows, x'' k) * ∑ l : Fin c.cols, (x ᵥ* c.toGame.A) l * y'' l := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₁ x y'' := by
              rw [hx''.sum_eq_one, one_mul, BimatrixGame.payoff₁_eq_dotProduct, dotProduct_mulVec]
              rfl
      have hAy : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (c.toGame.A *ᵥ y) k =
          c.toGame.payoff₁ x'' y := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (c.toGame.A *ᵥ y) k
            = ∑ k : Fin c.rows, x'' k * (c.toGame.A *ᵥ y) k * (∑ l : Fin c.cols, y'' l) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₁ x'' y := by
              rw [hy''.sum_eq_one]; simp [BimatrixGame.payoff₁_eq_dotProduct, dotProduct]
      have hC : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.payoff₁ x y =
          c.toGame.payoff₁ x y := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.payoff₁ x y
            = (∑ k : Fin c.rows, x'' k) * ((∑ l : Fin c.cols, y'' l) * c.toGame.payoff₁ x y) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₁ x y := by rw [hx''.sum_eq_one, hy''.sum_eq_one, one_mul, one_mul]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hA, hxA, hAy, hC]
    have hbilinJ : ∀ j : Fin c.cols,
        ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
          (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
            (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y) =
        (x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
          c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y := by
      intro j
      have hB : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.B k j =
          (x'' ᵥ* c.toGame.B) j := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.B k j
            = ∑ k : Fin c.rows, x'' k * c.toGame.B k j * (∑ l : Fin c.cols, y'' l) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = (x'' ᵥ* c.toGame.B) j := by rw [hy''.sum_eq_one]; simp [vecMul, dotProduct]
      have hBy : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (c.toGame.B *ᵥ y) k =
          c.toGame.payoff₂ x'' y := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (c.toGame.B *ᵥ y) k
            = ∑ k : Fin c.rows, x'' k * (c.toGame.B *ᵥ y) k * (∑ l : Fin c.cols, y'' l) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₂ x'' y := by
              rw [hy''.sum_eq_one, BimatrixGame.payoff₂_eq_dotProduct, dotProduct_comm,
                ← dotProduct_mulVec]
              simp [dotProduct]
      have hxB : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (x ᵥ* c.toGame.B) l =
          c.toGame.payoff₂ x y'' := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * (x ᵥ* c.toGame.B) l
            = (∑ k : Fin c.rows, x'' k) * ∑ l : Fin c.cols, y'' l * (x ᵥ* c.toGame.B) l := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₂ x y'' := by
              rw [hx''.sum_eq_one, one_mul, BimatrixGame.payoff₂_eq_dotProduct]; rfl
      have hC : ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.payoff₂ x y =
          c.toGame.payoff₂ x y := by
        calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l * c.toGame.payoff₂ x y
            = (∑ k : Fin c.rows, x'' k) * ((∑ l : Fin c.cols, y'' l) * c.toGame.payoff₂ x y) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => by
                rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun l _ => by ring
          _ = c.toGame.payoff₂ x y := by rw [hx''.sum_eq_one, hy''.sum_eq_one, one_mul, one_mul]
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hB, hBy, hxB, hC]
    have hrhs :
        ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
          ((∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
              (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y)) +
          (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
            (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
              (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y))) =
        (∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
          ((c.toGame.A *ᵥ y'') i - c.toGame.payoff₁ x y'' -
            c.toGame.payoff₁ x'' y + c.toGame.payoff₁ x y)) +
        (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
          ((x'' ᵥ* c.toGame.B) j - c.toGame.payoff₂ x'' y -
            c.toGame.payoff₂ x y'' + c.toGame.payoff₂ x y)) := by
      have hsplit :
          ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
            ((∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y)) +
            (∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y))) =
          (∑ k : Fin c.rows, ∑ l : Fin c.cols, ∑ i : Fin c.rows,
            x'' k * y'' l * (((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y))) +
          (∑ k : Fin c.rows, ∑ l : Fin c.cols, ∑ j : Fin c.cols,
            x'' k * y'' l * (((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
              (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y))) := by
        calc _ = ∑ k : Fin c.rows, ∑ l : Fin c.cols,
              ((∑ i : Fin c.rows, x'' k * y'' l *
                  (((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                    (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                      (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y))) +
              (∑ j : Fin c.cols, x'' k * y'' l *
                  (((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                    (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                      (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y)))) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
              rw [mul_add, Finset.mul_sum, Finset.mul_sum]
          _ = _ := by simp only [Finset.sum_add_distrib]
      rw [hsplit]
      congr 1
      · calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, ∑ i : Fin c.rows,
              x'' k * y'' l * (((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                  (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y))
            = ∑ i : Fin c.rows, ((st.uSum.getD i.1 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
                  (c.toGame.A i l - (x ᵥ* c.toGame.A) l -
                    (c.toGame.A *ᵥ y) k + c.toGame.payoff₁ x y) := by
              conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
          _ = _ := Finset.sum_congr rfl fun i _ => by rw [hbilinI i]
      · calc ∑ k : Fin c.rows, ∑ l : Fin c.cols, ∑ j : Fin c.cols,
              x'' k * y'' l * (((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                  (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y))
            = ∑ j : Fin c.cols, ((st.uSum.getD (c.rows + j.1) 0 : ℝ) / ((T : ℝ) * (K : ℝ))) *
                ∑ k : Fin c.rows, ∑ l : Fin c.cols, x'' k * y'' l *
                  (c.toGame.B k j - (c.toGame.B *ᵥ y) k -
                    (x ᵥ* c.toGame.B) l + c.toGame.payoff₂ x y) := by
              conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
          _ = _ := Finset.sum_congr rfl fun j _ => by rw [hbilinJ j]
    linarith

end Bridge

end Papers.arxiv_2204_11525
