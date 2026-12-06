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

public import Papers.arxiv_2204_11525.ImprovedStrategy
public import Papers.arxiv_2204_11525.Descent
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Executable Rational Improved Strategy-Construction Phase and Correctness

This module implements the integer-scaled rational Improved Strategy-Construction Phase
(`improvedCase4Scaled`, `improvedStrategyScaled`) and combines it with `runDescent` to form the
complete executable solver `computeApproxNash` / `computeApproxNashFor` on
`Cslib.GameTheory.BimatrixCode`.

## Main definitions

* `Papers.arxiv_2204_11525.ScaledStrat.toRatList`, `Papers.arxiv_2204_11525.ScaledStrat.mixRat`,
  `Papers.arxiv_2204_11525.scaledPayoff1`, `Papers.arxiv_2204_11525.scaledPayoff2`,
  `Papers.arxiv_2204_11525.scaledMaxRegret`, `Papers.arxiv_2204_11525.improvedCase4Scaled`,
  `Papers.arxiv_2204_11525.improvedStrategyScaled`: executable Section 4 construction.
* `Papers.arxiv_2204_11525.computeApproxNash`, `Papers.arxiv_2204_11525.computeApproxNashFor`:
  full executable `(1/3 + δ)`-approximate Nash equilibrium solver.

## Main results

* `Papers.arxiv_2204_11525.computeApproxNash_correct`,
  `Papers.arxiv_2204_11525.computeApproxNashFor_correct`: complete soundness theorems proving
  valid rational `StrategyPair` outputs achieving `(1/3 + 1/(k + 1))`-NE and `(1/3 + δ)`-NE.
* `Papers.arxiv_2204_11525.nonvacuity_isNormalizedCode`: concrete `2 × 2` rational witness.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Finset Matrix Mathlib.Tactic.Matrix

section RationalImprovedConstruction

/-- Convert an integer-scaled strategy into a list of rationals via `Rat.divInt`. -/
@[nolint defsWithUnderscore]
def ScaledStrat.toRatList (u : ScaledStrat) : List ℚ :=
  u.vec.map fun a => Rat.divInt a u.den

/-- Equation lemma for `ScaledStrat.toRatList`. -/
theorem ScaledStrat.toRatList_eq (u : ScaledStrat) :
    u.toRatList = u.vec.map fun a => Rat.divInt a u.den := by
  cases u; rw [ScaledStrat.toRatList]

/-- Rational-list validity and `strategyVec` agreement for a valid `ScaledStrat`. -/
theorem ScaledStrat.toRatList_spec {m : ℕ} {u : ScaledStrat} (hu : u.Valid m) :
    u.toRatList.length = m ∧
    (∀ q ∈ u.toRatList, 0 ≤ q) ∧
    u.toRatList.sum = 1 ∧
    BimatrixCode.strategyVec (n := m) u.toRatList = scaledVec u.vec u.den := by
  obtain ⟨hlen, hnn, hden, hsum⟩ := hu
  have hq_len : u.toRatList.length = m := by simp [ScaledStrat.toRatList, hlen]
  have hq_get : ∀ i < m, u.toRatList.getD i 0 = Rat.divInt (u.vec.getD i 0) u.den := fun i hi =>
    getD_map_of_lt u.vec (fun a => Rat.divInt a u.den) 0 0 (hlen.symm ▸ hi)
  refine ⟨hq_len, ?_, ?_, ?_⟩
  · intro q hq
    simp only [ScaledStrat.toRatList, List.mem_map] at hq
    rcases hq with ⟨a, ha, rfl⟩
    rw [Rat.divInt_eq_div]
    exact div_nonneg (Int.cast_nonneg (hnn a ha)) (Int.cast_nonneg hden.le)
  · rw [list_sum_eq_fin_sum u.toRatList hq_len 0]
    have h1 : ∑ i : Fin m, u.toRatList.getD i.1 0 =
        (∑ i : Fin m, (u.vec.getD i.1 0 : ℚ)) / (u.den : ℚ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hq_get i.1 i.2, Rat.divInt_eq_div]
    rw [h1]
    have h2 : ∑ i : Fin m, (u.vec.getD i.1 0 : ℚ) = (u.den : ℚ) := by
      have : (∑ i : Fin m, u.vec.getD i.1 0 : ℤ) = u.den := by
        rw [← list_sum_eq_fin_sum u.vec hlen 0]; exact hsum
      exact_mod_cast this
    rw [h2, div_self (Int.cast_ne_zero.2 hden.ne')]
  · ext i
    rw [BimatrixCode.strategyVec_apply, hq_get i.1 i.2, Rat.divInt_eq_div, scaledVec_apply]
    push_cast; rfl

/-- Exact integer-scaled convex combination of two `ScaledStrat`s with weight `p ∈ [0, 1]`. -/
@[nolint defsWithUnderscore]
def ScaledStrat.mixRat (len : ℕ) (p : ℚ) (u v : ScaledStrat) : ScaledStrat :=
  let pN : ℤ := p.num
  let pD : ℤ := (p.den : ℤ)
  { vec := (List.range len).map fun i =>
      pN * v.den * u.vec.getD i 0 + (pD - pN) * u.den * v.vec.getD i 0
    den := pD * u.den * v.den }

/-- Equation lemma for `ScaledStrat.mixRat`. -/
theorem ScaledStrat.mixRat_eq (len : ℕ) (p : ℚ) (u v : ScaledStrat) :
    ScaledStrat.mixRat len p u v =
      let pN : ℤ := p.num
      let pD : ℤ := (p.den : ℤ)
      { vec := (List.range len).map fun i =>
          pN * v.den * u.vec.getD i 0 + (pD - pN) * u.den * v.vec.getD i 0
        den := pD * u.den * v.den } := by
  rw [ScaledStrat.mixRat]

/-- Soundness of `ScaledStrat.mixRat` when `0 ≤ p ≤ 1`. -/
theorem ScaledStrat.mixRat_spec {len : ℕ} {p : ℚ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {u v : ScaledStrat} (hu : u.Valid len) (hv : v.Valid len) :
    let out := ScaledStrat.mixRat len p u v
    out.Valid len ∧
      scaledVec (m := len) out.vec out.den =
        mix (p : ℝ) (scaledVec (m := len) u.vec u.den) (scaledVec (m := len) v.vec v.den) := by
  obtain ⟨hu_len, hu_nn, hu_den, hu_sum⟩ := hu
  obtain ⟨hv_len, hv_nn, hv_den, hv_sum⟩ := hv
  have hpD_pos : (0 : ℤ) < (p.den : ℤ) := Int.natCast_pos.2 p.den_pos
  have : 0 ≤ p.num := Rat.num_nonneg.2 hp0
  have hpN_le : p.num ≤ (p.den : ℤ) := by
    have h1 : (p.num : ℚ) / (p.den : ℚ) ≤ 1 := by simpa [Rat.num_div_den] using hp1
    have hpD_Q : (0 : ℚ) < (p.den : ℚ) := Nat.cast_pos.2 p.den_pos
    have h2 : (p.num : ℚ) ≤ (p.den : ℚ) := (div_le_one hpD_Q).1 h1
    exact_mod_cast h2
  have hden_pos : 0 < (p.den : ℤ) * u.den * v.den := by positivity
  constructor
  · refine ⟨by simp [ScaledStrat.mixRat], ?_, hden_pos, ?_⟩
    · intro a ha
      simp only [ScaledStrat.mixRat, List.mem_map, List.mem_range] at ha
      rcases ha with ⟨i, hi, rfl⟩
      have h1 := hu_nn _ (getD_mem_of_lt (hu_len.symm ▸ hi) 0)
      have h2 := hv_nn _ (getD_mem_of_lt (hv_len.symm ▸ hi) 0)
      have : 0 ≤ (p.den : ℤ) - p.num := by omega
      positivity
    · dsimp only [ScaledStrat.mixRat]
      rw [List.sum_map_range, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← list_sum_eq_fin_sum u.vec hu_len 0, ← list_sum_eq_fin_sum v.vec hv_len 0, hu_sum, hv_sum]
      ring
  · ext i
    dsimp only [ScaledStrat.mixRat]
    rw [mix_apply, scaledVec_apply, scaledVec_apply, scaledVec_apply, getD_map_range _ _ 0 i.2]
    have hp_eq : (p : ℝ) = (p.num : ℝ) / ((p.den : ℤ) : ℝ) := by
      have hq : p = (p.num : ℚ) / (p.den : ℚ) := (Rat.num_div_den p).symm
      calc (p : ℝ) = (((p.num : ℚ) / (p.den : ℚ) : ℚ) : ℝ) := by rw [← hq]
        _ = (p.num : ℝ) / ((p.den : ℤ) : ℝ) := by push_cast; rfl
    rw [hp_eq]
    have hD_R : ((p.den : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hpD_pos.ne'
    have hu_R : (u.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hu_den.ne'
    have hv_R : (v.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hv_den.ne'
    push_cast
    field_simp [hD_R, hu_R, hv_R]

/-- Integer-scaled rational row payoff `R(x, y)` on integer matrix `A` scaled by `D`. -/
@[nolint defsWithUnderscore]
def scaledPayoff1 (D : ℤ) (m n : ℕ) (A : List (List ℤ)) (x y : ScaledStrat) : ℚ :=
  Rat.divInt (matBilinInt m n A x.vec y.vec) (D * x.den * y.den)

/-- Equation lemma for `scaledPayoff1`. -/
theorem scaledPayoff1_eq (D : ℤ) (m n : ℕ) (A : List (List ℤ)) (x y : ScaledStrat) :
    scaledPayoff1 D m n A x y =
      Rat.divInt (matBilinInt m n A x.vec y.vec) (D * x.den * y.den) := by
  rw [scaledPayoff1]

/-- Integer-scaled rational column payoff `C(x, y)` on transposed matrix `Bt` scaled by `D`. -/
@[nolint defsWithUnderscore]
def scaledPayoff2 (D : ℤ) (m n : ℕ) (Bt : List (List ℤ)) (x y : ScaledStrat) : ℚ :=
  Rat.divInt (matBilinInt n m Bt y.vec x.vec) (D * x.den * y.den)

/-- Equation lemma for `scaledPayoff2`. -/
theorem scaledPayoff2_eq (D : ℤ) (m n : ℕ) (Bt : List (List ℤ)) (x y : ScaledStrat) :
    scaledPayoff2 D m n Bt x y =
      Rat.divInt (matBilinInt n m Bt y.vec x.vec) (D * x.den * y.den) := by
  rw [scaledPayoff2]

/-- Integer-scaled rational maximum regret `g(x, y)` on `(A, Bt)` scaled by `D`. -/
@[nolint defsWithUnderscore]
def scaledMaxRegret (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ)) (x y : ScaledStrat) : ℚ :=
  let regR := Rat.divInt (x.den * maxListInt (matVecInt m n A y.vec) -
    matBilinInt m n A x.vec y.vec) (D * x.den * y.den)
  let regC := Rat.divInt (y.den * maxListInt (matVecInt n m Bt x.vec) -
    matBilinInt n m Bt y.vec x.vec) (D * x.den * y.den)
  max regR regC

/-- Equation lemma for `scaledMaxRegret`. -/
theorem scaledMaxRegret_eq (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ)) (x y : ScaledStrat) :
    scaledMaxRegret D m n A Bt x y =
      let regR := Rat.divInt (x.den * maxListInt (matVecInt m n A y.vec) -
        matBilinInt m n A x.vec y.vec) (D * x.den * y.den)
      let regC := Rat.divInt (y.den * maxListInt (matVecInt n m Bt x.vec) -
        matBilinInt n m Bt y.vec x.vec) (D * x.den * y.den)
      max regR regC := by
  rw [scaledMaxRegret]

/-- Pick whichever integer-scaled profile has smaller maximum regret. -/
@[nolint defsWithUnderscore]
def betterScaled (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ))
    (x1 y1 x2 y2 : ScaledStrat) : ScaledStrat × ScaledStrat :=
  if scaledMaxRegret D m n A Bt x1 y1 ≤ scaledMaxRegret D m n A Bt x2 y2 then (x1, y1) else (x2, y2)

/-- Equation lemma for `betterScaled`. -/
theorem betterScaled_eq (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ))
    (x1 y1 x2 y2 : ScaledStrat) :
    betterScaled D m n A Bt x1 y1 x2 y2 =
      if scaledMaxRegret D m n A Bt x1 y1 ≤ scaledMaxRegret D m n A Bt x2 y2 then (x1, y1)
      else (x2, y2) := by
  rw [betterScaled]

/-- Pure best-response row `ScaledStrat` against `y` on integer matrix `A`. -/
@[nolint defsWithUnderscore]
def bestRowScaled (m n : ℕ) (A : List (List ℤ)) (y : ScaledStrat) : ScaledStrat :=
  ⟨unitVec m (argmaxIdx (matVecInt m n A y.vec)), 1⟩

/-- Equation lemma for `bestRowScaled`. -/
theorem bestRowScaled_eq (m n : ℕ) (A : List (List ℤ)) (y : ScaledStrat) :
    bestRowScaled m n A y = ⟨unitVec m (argmaxIdx (matVecInt m n A y.vec)), 1⟩ := by
  cases y; rw [bestRowScaled]

/-- Generic Case 4 of the Improved Strategy-Construction Phase (`main.tex:387–398`) in exact
integer-scaled rational arithmetic (used directly for Case 4 and with swapped `(n, m, Bt, A)` for
Case 5). -/
@[nolint defsWithUnderscore]
def improvedCase4Scaled (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ))
    (x_s w wHat y_s z : ScaledStrat) : ScaledStrat × ScaledStrat :=
  let lam := scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z
  let mu := scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s
  let vr := scaledPayoff1 D m n A w y_s - scaledPayoff1 D m n A wHat y_s
  let tr := (scaledPayoff1 D m n A wHat z - scaledPayoff1 D m n A w z - vr) / 2
  let mh := scaledPayoff2 D m n Bt wHat z - scaledPayoff2 D m n Bt wHat y_s
  if (mu - lam) / 2 ≤ vr + tr ∧ mu - vr - tr ≤ mh then
    let p := (2 * (vr + tr) - (mu - lam)) / (2 * (vr + tr))
    betterScaled D m n A Bt (ScaledStrat.mixRat m p w wHat) z x_s y_s
  else
    let q := (1 - mu / 2 - tr) / (1 + mu / 2 - lam - tr)
    let yH := ScaledStrat.mixRat n (1 / 2) y_s z
    betterScaled D m n A Bt w (ScaledStrat.mixRat n (1 - q) yH z) x_s y_s

/-- Equation lemma for `improvedCase4Scaled`. -/
theorem improvedCase4Scaled_eq (D : ℤ) (m n : ℕ) (A Bt : List (List ℤ))
    (x_s w wHat y_s z : ScaledStrat) :
    improvedCase4Scaled D m n A Bt x_s w wHat y_s z =
      let lam := scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z
      let mu := scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s
      let vr := scaledPayoff1 D m n A w y_s - scaledPayoff1 D m n A wHat y_s
      let tr := (scaledPayoff1 D m n A wHat z - scaledPayoff1 D m n A w z - vr) / 2
      let mh := scaledPayoff2 D m n Bt wHat z - scaledPayoff2 D m n Bt wHat y_s
      if (mu - lam) / 2 ≤ vr + tr ∧ mu - vr - tr ≤ mh then
        let p := (2 * (vr + tr) - (mu - lam)) / (2 * (vr + tr))
        betterScaled D m n A Bt (ScaledStrat.mixRat m p w wHat) z x_s y_s
      else
        let q := (1 - mu / 2 - tr) / (1 + mu / 2 - lam - tr)
        let yH := ScaledStrat.mixRat n (1 / 2) y_s z
        betterScaled D m n A Bt w (ScaledStrat.mixRat n (1 - q) yH z) x_s y_s := by
  rw [improvedCase4Scaled]

/-- Complete executable integer-scaled Improved Strategy-Construction Phase (`main.tex:379–414`)
from a stopped `DescentState`. -/
@[nolint defsWithUnderscore]
def improvedStrategyScaled (c : BimatrixCode) (st : DescentState) (L : ℤ) :
    ScaledStrat × ScaledStrat :=
  let D := c.clearScale
  let m := c.rows
  let n := c.cols
  let A := clearMatA c
  let Bt := transposeInt m n (clearMatB c)
  let x_s : ScaledStrat := ⟨st.xNum, L⟩
  let y_s : ScaledStrat := ⟨st.yNum, L⟩
  let w := extractRowDual c st
  let z := extractColDual c st
  let lam := scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z
  let mu := scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s
  if min lam mu ≤ 1 / 2 then (x_s, y_s)
  else if 2 / 3 ≤ min lam mu then (w, z)
  else if max lam mu ≤ 2 / 3 then (x_s, y_s)
  else if lam ≤ 2 / 3 then
    let yH := ScaledStrat.mixRat n (1 / 2) y_s z
    let wHat := bestRowScaled m n A yH
    improvedCase4Scaled D m n A Bt x_s w wHat y_s z
  else
    let xH := ScaledStrat.mixRat m (1 / 2) x_s w
    let zHat := bestRowScaled n m Bt xH
    let sw := improvedCase4Scaled D n m Bt A y_s z zHat x_s w
    (sw.2, sw.1)

/-- Equation lemma for `improvedStrategyScaled`. -/
theorem improvedStrategyScaled_eq (c : BimatrixCode) (st : DescentState) (L : ℤ) :
    improvedStrategyScaled c st L =
      let D := c.clearScale
      let m := c.rows
      let n := c.cols
      let A := clearMatA c
      let Bt := transposeInt m n (clearMatB c)
      let x_s : ScaledStrat := ⟨st.xNum, L⟩
      let y_s : ScaledStrat := ⟨st.yNum, L⟩
      let w := extractRowDual c st
      let z := extractColDual c st
      let lam := scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z
      let mu := scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s
      if min lam mu ≤ 1 / 2 then (x_s, y_s)
      else if 2 / 3 ≤ min lam mu then (w, z)
      else if max lam mu ≤ 2 / 3 then (x_s, y_s)
      else if lam ≤ 2 / 3 then
        let yH := ScaledStrat.mixRat n (1 / 2) y_s z
        let wHat := bestRowScaled m n A yH
        improvedCase4Scaled D m n A Bt x_s w wHat y_s z
      else
        let xH := ScaledStrat.mixRat m (1 / 2) x_s w
        let zHat := bestRowScaled n m Bt xH
        let sw := improvedCase4Scaled D n m Bt A y_s z zHat x_s w
        (sw.2, sw.1) := by
  rw [improvedStrategyScaled]

/-- Main executable algorithm: given unary precision `k : ℕ` and `c : BimatrixCode`, compute a
rational `(1/3 + 1/(k + 1))`-approximate Nash equilibrium `StrategyPair`. -/
@[nolint defsWithUnderscore]
def computeApproxNash (k : ℕ) (c : BimatrixCode) : StrategyPair :=
  if isNormalizedB c then
    let st := runDescent k c
    let out := improvedStrategyScaled c st (descentGridL c (k + 3))
    { x := out.1.toRatList, y := out.2.toRatList }
  else
    { x := [], y := [] }

/-- Equation lemma for `computeApproxNash`. -/
theorem computeApproxNash_eq (k : ℕ) (c : BimatrixCode) :
    computeApproxNash k c =
      if isNormalizedB c then
        let st := runDescent k c
        let out := improvedStrategyScaled c st (descentGridL c (k + 3))
        { x := out.1.toRatList, y := out.2.toRatList }
      else
        { x := [], y := [] } := by
  rw [computeApproxNash]

/-- Fixed-`δ` wrapper: for any rational `δ > 0`, sets `k = δ.den` (so `1 / (k + 1) < 1 / δ.den ≤ δ`)
and runs `computeApproxNash k c`, achieving a `(1/3 + δ)`-approximate Nash equilibrium. -/
@[nolint defsWithUnderscore]
def computeApproxNashFor (δ : ℚ) (c : BimatrixCode) : StrategyPair :=
  computeApproxNash δ.den c

/-- Equation lemma for `computeApproxNashFor`. -/
theorem computeApproxNashFor_eq (δ : ℚ) (c : BimatrixCode) :
    computeApproxNashFor δ c = computeApproxNash δ.den c := by
  rw [computeApproxNashFor]

/-- Generic real-cast bridge for `scaledPayoff1`, `scaledPayoff2`, `scaledMaxRegret`, and
`bestRowScaled` on any bimatrix game whose matrices are integer-cleared by `D > 0`. -/
private lemma generic_matrix_casts {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {D : ℤ} (hD : 0 < D)
    {G : BimatrixGame (Fin m) (Fin n)} {A Bt : List (List ℤ)}
    (hA : ∀ (i : Fin m) (j : Fin n), ((rowEntry A i.1 j.1 : ℤ) : ℝ) = (D : ℝ) * G.A i j)
    (hBt : ∀ (i : Fin m) (j : Fin n), ((rowEntry Bt j.1 i.1 : ℤ) : ℝ) = (D : ℝ) * G.B i j) :
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (∀ (x y : ScaledStrat), 0 < x.den → 0 < y.den →
      (scaledPayoff1 D m n A x y : ℝ) =
        G.payoff₁ (scaledVec x.vec x.den) (scaledVec y.vec y.den)) ∧
    (∀ (x y : ScaledStrat), 0 < x.den → 0 < y.den →
      (scaledPayoff2 D m n Bt x y : ℝ) =
        G.payoff₂ (scaledVec x.vec x.den) (scaledVec y.vec y.den)) ∧
    (∀ (x y : ScaledStrat), 0 < x.den → 0 < y.den →
      (scaledMaxRegret D m n A Bt x y : ℝ) =
        maxRegret G (scaledVec x.vec x.den) (scaledVec y.vec y.den)) ∧
    (∀ (y : ScaledStrat), 0 < y.den →
      (bestRowScaled m n A y).Valid m ∧
      G.IsBestResponse₁
        (scaledVec (m := m) (bestRowScaled m n A y).vec (bestRowScaled m n A y).den)
        (scaledVec (m := n) y.vec y.den)) := by
  intro _ _
  have hD_R : (0 : ℝ) < (D : ℝ) := Int.cast_pos.2 hD
  have hmvA : ∀ (y : ScaledStrat), 0 < y.den → ∀ i : Fin m,
      (((matVecInt m n A y.vec).getD i.1 0 : ℤ) : ℝ) =
        (D : ℝ) * (y.den : ℝ) * (G.A *ᵥ scaledVec y.vec y.den) i := by
    intro y hy i
    rw [matVecInt_eq, getD_map_range _ _ 0 i.2, dotProduct_eq_fin_sum]
    push_cast
    rw [mulVec, dotProduct, mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hre : (A.getD i.1 []).getD j.1 0 = rowEntry A i.1 j.1 := rfl
    rw [hre, hA i j, scaledVec_apply]
    have hyR : (y.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy.ne'
    field_simp [hyR]
  have hmvBt : ∀ (x : ScaledStrat), 0 < x.den → ∀ j : Fin n,
      (((matVecInt n m Bt x.vec).getD j.1 0 : ℤ) : ℝ) =
        (D : ℝ) * (x.den : ℝ) * (scaledVec x.vec x.den ᵥ* G.B) j := by
    intro x hx j
    rw [matVecInt_eq, getD_map_range _ _ 0 j.2, dotProduct_eq_fin_sum]
    push_cast
    rw [vecMul, dotProduct, mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : (Bt.getD j.1 []).getD i.1 0 = rowEntry Bt j.1 i.1 := rfl
    rw [hre, hBt i j, scaledVec_apply]
    have hxR : (x.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx.ne'
    field_simp [hxR]
  have hbilinA : ∀ (x y : ScaledStrat), 0 < x.den → 0 < y.den →
      ((matBilinInt m n A x.vec y.vec : ℤ) : ℝ) =
        (D : ℝ) * (x.den : ℝ) * (y.den : ℝ) *
          G.payoff₁ (scaledVec x.vec x.den) (scaledVec y.vec y.den) := by
    intro x y hx hy
    rw [matBilinInt_eq, dotProduct_eq_fin_sum]
    push_cast
    rw [BimatrixGame.payoff₁_eq_dotProduct, dotProduct, mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmvA y hy i, scaledVec_apply]
    have hxR : (x.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx.ne'
    field_simp [hxR]
  have hbilinBt : ∀ (x y : ScaledStrat), 0 < x.den → 0 < y.den →
      ((matBilinInt n m Bt y.vec x.vec : ℤ) : ℝ) =
        (D : ℝ) * (x.den : ℝ) * (y.den : ℝ) *
          G.payoff₂ (scaledVec x.vec x.den) (scaledVec y.vec y.den) := by
    intro x y hx hy
    rw [matBilinInt_eq, dotProduct_eq_fin_sum]
    push_cast
    rw [BimatrixGame.payoff₂_eq_dotProduct, dotProduct, mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hmvBt x hx j, scaledVec_apply]
    have hyR : (y.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy.ne'
    field_simp [hyR]
  have hmaxA : ∀ (y : ScaledStrat), 0 < y.den →
      ((maxListInt (matVecInt m n A y.vec) : ℤ) : ℝ) =
        (D : ℝ) * (y.den : ℝ) * maxRowPayoff G (scaledVec y.vec y.den) := by
    intro y hy
    set v := matVecInt m n A y.vec
    have hlen : v.length = m := length_matVecInt _ _ _ _
    have hidx : argmaxIdx v < m := by have h := argmaxIdx_lt (by rw [hlen]; exact hm); omega
    have hDy : (0 : ℝ) < (D : ℝ) * (y.den : ℝ) := mul_pos hD_R (Int.cast_pos.2 hy)
    refine le_antisymm ?_ ?_
    · rw [maxListInt_eq, hmvA y hy ⟨argmaxIdx v, hidx⟩]
      exact mul_le_mul_of_nonneg_left (mulVec_A_le_maxRowPayoff G _ _) hDy.le
    · rw [mul_comm ((D : ℝ) * (y.den : ℝ)), ← le_div_iff₀ hDy, maxRowPayoff_le_iff]
      intro i
      rw [le_div_iff₀ hDy, mul_comm]
      have hle : ((v.getD i.1 0 : ℤ) : ℝ) ≤ ((maxListInt v : ℤ) : ℝ) := by
        exact_mod_cast getD_le_maxListInt (by rw [hlen]; exact i.2)
      rwa [hmvA y hy i] at hle
  have hmaxBt : ∀ (x : ScaledStrat), 0 < x.den →
      ((maxListInt (matVecInt n m Bt x.vec) : ℤ) : ℝ) =
        (D : ℝ) * (x.den : ℝ) * maxColPayoff G (scaledVec x.vec x.den) := by
    intro x hx
    set v := matVecInt n m Bt x.vec
    have hlen : v.length = n := length_matVecInt _ _ _ _
    have hidx : argmaxIdx v < n := by have h := argmaxIdx_lt (by rw [hlen]; exact hn); omega
    have hDx : (0 : ℝ) < (D : ℝ) * (x.den : ℝ) := mul_pos hD_R (Int.cast_pos.2 hx)
    refine le_antisymm ?_ ?_
    · rw [maxListInt_eq, hmvBt x hx ⟨argmaxIdx v, hidx⟩]
      exact mul_le_mul_of_nonneg_left (vecMul_B_le_maxColPayoff G _ _) hDx.le
    · rw [mul_comm ((D : ℝ) * (x.den : ℝ)), ← le_div_iff₀ hDx, maxColPayoff_le_iff]
      intro j
      rw [le_div_iff₀ hDx, mul_comm]
      have hle : ((v.getD j.1 0 : ℤ) : ℝ) ≤ ((maxListInt v : ℤ) : ℝ) := by
        exact_mod_cast getD_le_maxListInt (by rw [hlen]; exact j.2)
      rwa [hmvBt x hx j] at hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y hx hy
    dsimp only [scaledPayoff1]; rw [Rat.divInt_eq_div]; push_cast
    rw [hbilinA x y hx hy]
    have hxR : (x.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx.ne'
    have hyR : (y.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy.ne'
    field_simp [hD_R.ne', hxR, hyR]
  · intro x y hx hy
    dsimp only [scaledPayoff2]; rw [Rat.divInt_eq_div]; push_cast
    rw [hbilinBt x y hx hy]
    have hxR : (x.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx.ne'
    have hyR : (y.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy.ne'
    field_simp [hD_R.ne', hxR, hyR]
  · intro x y hx hy
    dsimp only [scaledMaxRegret]
    rw [Rat.cast_max, Rat.divInt_eq_div, Rat.divInt_eq_div]
    push_cast
    rw [hmaxA y hy, hbilinA x y hx hy, hmaxBt x hx, hbilinBt x y hx hy, maxRegret_eq, rowRegret_eq,
      colRegret_eq]
    have hxR : (x.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hx.ne'
    have hyR : (y.den : ℝ) ≠ 0 := Int.cast_ne_zero.2 hy.ne'
    congr 1 <;> [field_simp [hD_R.ne', hxR, hyR]; field_simp [hD_R.ne', hxR, hyR]]
  · intro y hy
    set v := matVecInt m n A y.vec
    have hlen : v.length = m := length_matVecInt _ _ _ _
    have hidx : argmaxIdx v < m := by have h := argmaxIdx_lt (by rw [hlen]; exact hm); omega
    refine ⟨⟨length_unitVec _ _, unitVec_nonneg _ _, by dsimp only [bestRowScaled]; norm_num,
      sum_unitVec hidx⟩, ?_⟩
    dsimp only [bestRowScaled]
    rw [scaledVec_unitVec hidx, BimatrixGame.isBestResponse₁_iff_le_payoff₁]
    refine ⟨isMixedStrategy_single _, fun i => ?_⟩
    rw [payoff₁_single]
    have hDy : (0 : ℝ) < (D : ℝ) * (y.den : ℝ) := mul_pos hD_R (Int.cast_pos.2 hy)
    have hle : ((v.getD i.1 0 : ℤ) : ℝ) ≤ ((maxListInt v : ℤ) : ℝ) := by
      exact_mod_cast getD_le_maxListInt (by rw [hlen]; exact i.2)
    rw [maxListInt_eq, hmvA y hy i, hmvA y hy ⟨argmaxIdx v, hidx⟩] at hle
    exact le_of_mul_le_mul_left hle hDy

/-- Exact transfer of `improvedCase4Scaled` to the Case 4 `(1/3 + max δ (2 * ρ))`-NE guarantee
(works identically for Case 4 on `c.toGame` and Case 5 on `c.toGame.swap`). -/
private lemma improvedCase4Scaled_spec {m n : ℕ} [Nonempty (Fin m)] [Nonempty (Fin n)]
    (hm : 0 < m) (hn : 0 < n) {D : ℤ} (hD : 0 < D)
    {G : BimatrixGame (Fin m) (Fin n)} (hG : IsNormalized G) {A Bt : List (List ℤ)}
    (hA : ∀ (i : Fin m) (j : Fin n), ((rowEntry A i.1 j.1 : ℤ) : ℝ) = (D : ℝ) * G.A i j)
    (hBt : ∀ (i : Fin m) (j : Fin n), ((rowEntry Bt j.1 i.1 : ℤ) : ℝ) = (D : ℝ) * G.B i j)
    {δ ρ : ℝ} (hδ : 0 ≤ δ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 12)
    (SData : StationaryDualData G δ ρ)
    {x_s w wHat y_s z : ScaledStrat}
    (hx_v : x_s.Valid m) (hw_v : w.Valid m) (hwH_v : wHat.Valid m)
    (hy_v : y_s.Valid n) (hz_v : z.Valid n)
    (hx_eq : SData.x_s = scaledVec x_s.vec x_s.den)
    (hy_eq : SData.y_s = scaledVec y_s.vec y_s.den)
    (hw_eq : SData.w = scaledVec w.vec w.den)
    (hz_eq : SData.z = scaledVec z.vec z.den)
    (hwHat : G.IsBestResponse₁ (scaledVec wHat.vec wHat.den) (yHat SData.y_s SData.z))
    (hlam_lo : 1 / 2 < lambdaParam G SData.x_s SData.w SData.z)
    (hlam_hi : lambdaParam G SData.x_s SData.w SData.z ≤ 2 / 3)
    (hmu_lo : 2 / 3 < muParam G SData.w SData.y_s SData.z) :
    let out := improvedCase4Scaled D m n A Bt x_s w wHat y_s z
    out.1.Valid m ∧ out.2.Valid n ∧
      IsApproxNash G (1 / 3 + max δ (2 * ρ))
        (scaledVec out.1.vec out.1.den) (scaledVec out.2.vec out.2.den) := by
  intro out
  obtain ⟨hp1, hp2, hmr, -⟩ := generic_matrix_casts hm hn hD hA hBt
  have hlam_cast :
      ((scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z : ℚ) : ℝ) =
        lambdaParam G SData.x_s SData.w SData.z := by
    push_cast
    rw [hp1 w z hw_v.2.2.1 hz_v.2.2.1, hp1 x_s z hx_v.2.2.1 hz_v.2.2.1,
      ← hw_eq, ← hz_eq, ← hx_eq, lambdaParam_eq]
  have hmu_cast :
      ((scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s : ℚ) : ℝ) =
        muParam G SData.w SData.y_s SData.z := by
    push_cast
    rw [hp2 w z hw_v.2.2.1 hz_v.2.2.1, hp2 w y_s hw_v.2.2.1 hy_v.2.2.1,
      ← hw_eq, ← hz_eq, ← hy_eq, muParam_eq]
  have hvr_cast :
      ((scaledPayoff1 D m n A w y_s - scaledPayoff1 D m n A wHat y_s : ℚ) : ℝ) =
        vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s := by
    push_cast
    rw [hp1 w y_s hw_v.2.2.1 hy_v.2.2.1, hp1 wHat y_s hwH_v.2.2.1 hy_v.2.2.1,
      ← hw_eq, ← hy_eq, vRow_eq]
  have htr_cast :
      (((scaledPayoff1 D m n A wHat z - scaledPayoff1 D m n A w z -
          (scaledPayoff1 D m n A w y_s - scaledPayoff1 D m n A wHat y_s)) / 2 : ℚ) : ℝ) =
        tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z := by
    push_cast
    rw [hp1 wHat z hwH_v.2.2.1 hz_v.2.2.1, hp1 w z hw_v.2.2.1 hz_v.2.2.1,
      hp1 w y_s hw_v.2.2.1 hy_v.2.2.1, hp1 wHat y_s hwH_v.2.2.1 hy_v.2.2.1,
      ← hw_eq, ← hz_eq, ← hy_eq, tRow_eq, yHat_eq, payoff₁_mix_right, payoff₁_mix_right]
    ring
  have hmh_cast :
      ((scaledPayoff2 D m n Bt wHat z - scaledPayoff2 D m n Bt wHat y_s : ℚ) : ℝ) =
        muHat G (scaledVec wHat.vec wHat.den) SData.y_s SData.z := by
    push_cast
    rw [hp2 wHat z hwH_v.2.2.1 hz_v.2.2.1, hp2 wHat y_s hwH_v.2.2.1 hy_v.2.2.1,
      ← hz_eq, ← hy_eq, muHat_eq]
  have hbetter : ∀ (x1 y1 x2 y2 : ScaledStrat) (ε : ℝ),
      x1.Valid m → y1.Valid n → x2.Valid m → y2.Valid n →
      (IsApproxNash G ε (scaledVec x1.vec x1.den) (scaledVec y1.vec y1.den) ∨
        IsApproxNash G ε (scaledVec x2.vec x2.den) (scaledVec y2.vec y2.den)) →
      let b := betterScaled D m n A Bt x1 y1 x2 y2
      b.1.Valid m ∧ b.2.Valid n ∧
        IsApproxNash G ε (scaledVec b.1.vec b.1.den) (scaledVec b.2.vec b.2.den) := by
    intro x1 y1 x2 y2 ε hx1 hy1 hx2 hy2 hor
    have h1m : IsMixedStrategy (scaledVec (m := m) x1.vec x1.den) :=
      isMixedStrategy_scaledVec hx1.1 hx1.2.1 hx1.2.2.1 hx1.2.2.2
    have h1n : IsMixedStrategy (scaledVec (m := n) y1.vec y1.den) :=
      isMixedStrategy_scaledVec hy1.1 hy1.2.1 hy1.2.2.1 hy1.2.2.2
    have h2m : IsMixedStrategy (scaledVec (m := m) x2.vec x2.den) :=
      isMixedStrategy_scaledVec hx2.1 hx2.2.1 hx2.2.2.1 hx2.2.2.2
    have h2n : IsMixedStrategy (scaledVec (m := n) y2.vec y2.den) :=
      isMixedStrategy_scaledVec hy2.1 hy2.2.1 hy2.2.2.1 hy2.2.2.2
    dsimp only [betterScaled]
    have hiff :
        (scaledMaxRegret D m n A Bt x1 y1 ≤ scaledMaxRegret D m n A Bt x2 y2) ↔
        (maxRegret G (scaledVec x1.vec x1.den) (scaledVec y1.vec y1.den) ≤
          maxRegret G (scaledVec x2.vec x2.den) (scaledVec y2.vec y2.den)) := by
      rw [← hmr x1 y1 hx1.2.2.1 hy1.2.2.1, ← hmr x2 y2 hx2.2.2.1 hy2.2.2.1, Rat.cast_le]
    split_ifs with hle
    · refine ⟨hx1, hy1, ?_⟩
      rcases hor with ha | hb
      · exact ha
      · exact isApproxNash_iff.2 ⟨h1m, h1n,
          (hiff.1 hle).trans (isApproxNash_iff.1 hb).2.2⟩
    · refine ⟨hx2, hy2, ?_⟩
      rcases hor with ha | hb
      · have hlt : maxRegret G (scaledVec x2.vec x2.den) (scaledVec y2.vec y2.den) ≤
            maxRegret G (scaledVec x1.vec x1.den) (scaledVec y1.vec y1.den) :=
          le_of_not_ge (fun h => hle (hiff.2 h))
        exact isApproxNash_iff.2 ⟨h2m, h2n,
          hlt.trans (isApproxNash_iff.1 ha).2.2⟩
      · exact hb
  set lamQ := scaledPayoff1 D m n A w z - scaledPayoff1 D m n A x_s z
  set muQ := scaledPayoff2 D m n Bt w z - scaledPayoff2 D m n Bt w y_s
  set vrQ := scaledPayoff1 D m n A w y_s - scaledPayoff1 D m n A wHat y_s
  set trQ := (scaledPayoff1 D m n A wHat z - scaledPayoff1 D m n A w z - vrQ) / 2
  set mhQ := scaledPayoff2 D m n Bt wHat z - scaledPayoff2 D m n Bt wHat y_s
  have hcond_iff :
      ((muQ - lamQ) / 2 ≤ vrQ + trQ ∧ muQ - vrQ - trQ ≤ mhQ) ↔
      ((muParam G SData.w SData.y_s SData.z - lambdaParam G SData.x_s SData.w SData.z) / 2 ≤
          vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s +
            tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z ∧
        muParam G SData.w SData.y_s SData.z -
            vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s -
            tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z ≤
          muHat G (scaledVec wHat.vec wHat.den) SData.y_s SData.z) := by
    rw [← Rat.cast_le (K := ℝ), ← Rat.cast_le (K := ℝ)]
    push_cast
    rw [hlam_cast, hmu_cast, hvr_cast, htr_cast, hmh_cast]
  dsimp only [out, improvedCase4Scaled]
  split_ifs with h41
  · have h41R := hcond_iff.1 h41
    obtain ⟨hp0R, hp1R, hR, hC⟩ :=
      lemma_case4_1_payoffs hG SData hwHat (by linarith) h41R.1 h41R.2
    have hwH_mix : IsMixedStrategy (scaledVec (m := m) wHat.vec wHat.den) :=
      isMixedStrategy_scaledVec hwH_v.1 hwH_v.2.1 hwH_v.2.2.1 hwH_v.2.2.2
    have hres := lemma_case4_1_approx_nash hG SData hwH_mix (by linarith) (by linarith)
      hp0R hp1R hR hC
    set pQ : ℚ := (2 * (vrQ + trQ) - (muQ - lamQ)) / (2 * (vrQ + trQ))
    have hpQ_cast : (pQ : ℝ) =
        pCase41 (lambdaParam G SData.x_s SData.w SData.z) (muParam G SData.w SData.y_s SData.z)
          (vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s)
          (tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z) := by
      dsimp only [pQ]; rw [pCase41_eq]; push_cast
      rw [hlam_cast, hmu_cast, hvr_cast, htr_cast]
    have hpQ0 : 0 ≤ pQ := by
      rw [← Rat.cast_nonneg (K := ℝ), hpQ_cast]; exact hp0R
    have hpQ1 : pQ ≤ 1 := by
      rw [← Rat.cast_le (K := ℝ), hpQ_cast]; simpa using hp1R
    obtain ⟨hmix_v, hmix_eq⟩ := ScaledStrat.mixRat_spec hpQ0 hpQ1 hw_v hwH_v
    refine hbetter _ _ _ _ _ hmix_v hz_v hx_v hy_v ?_
    rw [hmix_eq, hpQ_cast, ← hw_eq, ← hz_eq, ← hx_eq, ← hy_eq]
    rcases hres with hstat | hcand
    · exact .inr (hstat.mono (by linarith [le_max_left δ (2 * ρ)]))
    · exact .inl (hcand.mono (by linarith [le_max_left δ (2 * ρ)]))
  · have h41R : ¬ ((muParam G SData.w SData.y_s SData.z -
          lambdaParam G SData.x_s SData.w SData.z) / 2 ≤
        vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s +
          tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z ∧
      muParam G SData.w SData.y_s SData.z -
          vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s -
          tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z ≤
        muHat G (scaledVec wHat.vec wHat.den) SData.y_s SData.z) :=
      fun h => h41 (hcond_iff.2 h)
    have h42 :
        vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s +
          tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z <
            (muParam G SData.w SData.y_s SData.z - lambdaParam G SData.x_s SData.w SData.z) / 2 ∨
        muHat G (scaledVec wHat.vec wHat.den) SData.y_s SData.z <
          muParam G SData.w SData.y_s SData.z -
            vRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s -
            tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z := by
      by_contra h; push Not at h; exact h41R h
    obtain ⟨-, hq0R, hq1R, -, -⟩ :=
      lemma_bound_w_mix_yHat_z hG SData hwHat hρ0 hρ1 hlam_lo (by linarith)
    have hres := lemma_4_2_approx hG SData hwHat hρ0 hρ1 hlam_lo hlam_hi hmu_lo h42
    set qQ : ℚ := (1 - muQ / 2 - trQ) / (1 + muQ / 2 - lamQ - trQ)
    have hqQ_cast : (qQ : ℝ) =
        qCase42 (lambdaParam G SData.x_s SData.w SData.z) (muParam G SData.w SData.y_s SData.z)
          (tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z) := by
      dsimp only [qQ]; rw [qCase42_eq]; push_cast
      rw [hlam_cast, hmu_cast, htr_cast]
    have h1q0 : 0 ≤ 1 - qQ := by
      rw [← Rat.cast_nonneg (K := ℝ)]; push_cast; rw [hqQ_cast]; linarith
    have h1q1 : 1 - qQ ≤ 1 := by
      rw [← Rat.cast_le (K := ℝ)]; push_cast; rw [hqQ_cast]; linarith
    obtain ⟨hyH_v, hyH_eq⟩ := ScaledStrat.mixRat_spec (p := (1 / 2 : ℚ))
      (by norm_num) (by norm_num) hy_v hz_v
    obtain ⟨hmix_v, hmix_eq⟩ := ScaledStrat.mixRat_spec h1q0 h1q1 hyH_v hz_v
    refine hbetter _ _ _ _ _ hw_v hmix_v hx_v hy_v ?_
    have hyH_yHat : scaledVec (m := n) (ScaledStrat.mixRat n (1 / 2) y_s z).vec
        (ScaledStrat.mixRat n (1 / 2) y_s z).den = yHat SData.y_s SData.z := by
      rw [hyH_eq, ← hy_eq, ← hz_eq, yHat_eq]; push_cast; rfl
    have h1q_cast : ((1 - qQ : ℚ) : ℝ) =
        1 - qCase42 (lambdaParam G SData.x_s SData.w SData.z)
          (muParam G SData.w SData.y_s SData.z)
          (tRow G SData.w (scaledVec wHat.vec wHat.den) SData.y_s SData.z) := by
      push_cast; rw [hqQ_cast]
    rw [hmix_eq, hyH_yHat, h1q_cast, ← hw_eq, ← hz_eq, ← hx_eq, ← hy_eq]
    rcases hres with hstat | hcand
    · exact .inr (hstat.mono (by linarith [le_max_left δ (2 * ρ)]))
    · exact .inl (hcand.mono (by linarith [le_max_right δ (2 * ρ)]))

/-- **Complete Correctness of `computeApproxNash`** (`main.tex:425–427`):
For every `k : ℕ` and normalized `BimatrixCode` `c`, `computeApproxNash k c` returns a valid
rational `StrategyPair` (correct lengths, nonnegative entries summing to `1`) whose induced
mixed strategy profile is a `(1/3 + 1/(k + 1))`-approximate Nash equilibrium of `c.toGame`. -/
theorem computeApproxNash_correct (k : ℕ) {c : BimatrixCode} (hc : IsNormalizedCode c) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let out := computeApproxNash k c
    out.x.length = c.rows ∧ (∀ q ∈ out.x, 0 ≤ q) ∧ out.x.sum = 1 ∧
    out.y.length = c.cols ∧ (∀ q ∈ out.y, 0 ≤ q) ∧ out.y.sum = 1 ∧
    IsApproxNash c.toGame (1 / 3 + 1 / ((k : ℝ) + 1))
      (BimatrixCode.strategyVec out.x) (BimatrixCode.strategyVec out.y) := by
  intro _ _ out
  have hnormB : isNormalizedB c = true := (isNormalizedCode_iff_isNormalizedB c).1 hc
  set s := k + 3
  set L := descentGridL c s
  set st := runDescent k c
  obtain ⟨-, hx_v, hy_v, hw_v, hz_v, D, hx_eq, hy_eq, hw_eq, hz_eq⟩ := runDescent_spec k hc
  have hm := hc.rows_pos
  have hn := hc.cols_pos
  have hD_pos := BimatrixCode.clearScale_pos c
  have hA : ∀ (i : Fin c.rows) (j : Fin c.cols),
      ((rowEntry (clearMatA c) i.1 j.1 : ℤ) : ℝ) = (c.clearScale : ℝ) * c.toGame.A i j :=
    fun i j => rowEntry_clearMatA_cast hc.wellFormed i j
  have hBt : ∀ (i : Fin c.rows) (j : Fin c.cols),
      ((rowEntry (transposeInt c.rows c.cols (clearMatB c)) j.1 i.1 : ℤ) : ℝ) =
        (c.clearScale : ℝ) * c.toGame.B i j := fun i j => by
    rw [rowEntry_transposeInt _ i.2 j.2]
    exact rowEntry_clearMatB_cast hc.wellFormed i j
  have hA_swap : ∀ (j : Fin c.cols) (i : Fin c.rows),
      ((rowEntry (transposeInt c.rows c.cols (clearMatB c)) j.1 i.1 : ℤ) : ℝ) =
        (c.clearScale : ℝ) * c.toGame.swap.A j i := fun j i => by
    simpa only [BimatrixGame.swap_A, transpose_apply] using hBt i j
  have hBt_swap : ∀ (j : Fin c.cols) (i : Fin c.rows),
      ((rowEntry (clearMatA c) i.1 j.1 : ℤ) : ℝ) =
        (c.clearScale : ℝ) * c.toGame.swap.B j i := fun j i => by
    simpa only [BimatrixGame.swap_B, transpose_apply] using hA i j
  obtain ⟨hp1, hp2, -, hbr1⟩ := generic_matrix_casts hm hn hD_pos hA hBt
  obtain ⟨-, -, -, hbr2⟩ := generic_matrix_casts hn hm hD_pos hA_swap hBt_swap
  have hδ0 : (0 : ℝ) ≤ 3 / (4 * (s : ℝ)) := by positivity
  have hρ0 : (0 : ℝ) ≤ 1 / (12 * (s : ℝ)) := by positivity
  have hρ1 : 1 / (12 * (s : ℝ)) ≤ 1 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 12)]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by dsimp only [s]; norm_cast; omega
    linarith
  have hbound_eps :
      1 / 3 + max (3 / (4 * (s : ℝ))) (2 * (1 / (12 * (s : ℝ)))) ≤
        1 / 3 + 1 / ((k : ℝ) + 1) := by
    have hsR : (0 : ℝ) < (s : ℝ) := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hks : (k : ℝ) + 1 ≤ (s : ℝ) := by dsimp only [s]; push_cast; linarith
    have h1 : 3 / (4 * (s : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) hk1]; linarith
    have h2 : 2 * (1 / (12 * (s : ℝ))) ≤ 1 / ((k : ℝ) + 1) := by
      rw [show 2 * (1 / (12 * (s : ℝ))) = 1 / (6 * (s : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) hk1]
      linarith
    linarith [max_le h1 h2]
  set x_s : ScaledStrat := ⟨st.xNum, L⟩
  set y_s : ScaledStrat := ⟨st.yNum, L⟩
  set w := extractRowDual c st
  set z := extractColDual c st
  set lamQ := scaledPayoff1 c.clearScale c.rows c.cols (clearMatA c) w z -
    scaledPayoff1 c.clearScale c.rows c.cols (clearMatA c) x_s z
  set muQ := scaledPayoff2 c.clearScale c.rows c.cols
    (transposeInt c.rows c.cols (clearMatB c)) w z -
    scaledPayoff2 c.clearScale c.rows c.cols
      (transposeInt c.rows c.cols (clearMatB c)) w y_s
  have hlam_cast : (lamQ : ℝ) = lambdaParam c.toGame D.x_s D.w D.z := by
    dsimp only [lamQ]; push_cast
    rw [hp1 w z hw_v.2.2.1 hz_v.2.2.1, hp1 x_s z hx_v.2.2.1 hz_v.2.2.1,
      ← hw_eq, ← hz_eq, ← hx_eq, lambdaParam_eq]
  have hmu_cast : (muQ : ℝ) = muParam c.toGame D.w D.y_s D.z := by
    dsimp only [muQ]; push_cast
    rw [hp2 w z hw_v.2.2.1 hz_v.2.2.1, hp2 w y_s hw_v.2.2.1 hy_v.2.2.1,
      ← hw_eq, ← hz_eq, ← hy_eq, muParam_eq]
  have hscaled_res :
      let res := improvedStrategyScaled c st L
      res.1.Valid c.rows ∧ res.2.Valid c.cols ∧
        IsApproxNash c.toGame (1 / 3 + 1 / ((k : ℝ) + 1))
          (scaledVec res.1.vec res.1.den) (scaledVec res.2.vec res.2.den) := by
    obtain ⟨hg1, hg2, hg3⟩ := lemma_TS_good_cases hc.toGame_isNormalized hδ0 D
    dsimp only [improvedStrategyScaled]
    split_ifs with c1 c2 c3 c4
    · have c1Q : min lamQ muQ ≤ 1 / 2 := c1
      have c1R : min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) ≤ 1 / 2 := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_le (K := ℝ)).2 c1Q
      refine ⟨hx_v, hy_v, ?_⟩
      rw [← hx_eq, ← hy_eq]
      exact (hg1 c1R).mono
        (by linarith [le_max_left (3 / (4 * (s : ℝ))) (2 * (1 / (12 * (s : ℝ))))])
    · have c2Q : 2 / 3 ≤ min lamQ muQ := c2
      have c2R : 2 / 3 ≤ min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_le (K := ℝ)).2 c2Q
      refine ⟨hw_v, hz_v, ?_⟩
      rw [← hw_eq, ← hz_eq]
      exact (hg2 c2R).mono
        (by linarith [le_max_left (3 / (4 * (s : ℝ))) (2 * (1 / (12 * (s : ℝ))))])
    · push Not at c1
      have c1Q : 1 / 2 < min lamQ muQ := c1
      have c3Q : max lamQ muQ ≤ 2 / 3 := c3
      have c1R : 1 / 2 < min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_lt (K := ℝ)).2 c1Q
      have c3R : max (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) ≤ 2 / 3 := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_max]
        simpa using (Rat.cast_le (K := ℝ)).2 c3Q
      refine ⟨hx_v, hy_v, ?_⟩
      rw [← hx_eq, ← hy_eq]
      exact (hg3 ⟨c1R, c3R⟩).mono
        (by linarith [le_max_left (3 / (4 * (s : ℝ))) (2 * (1 / (12 * (s : ℝ))))])
    · push Not at c1 c2 c3
      have c1Q : 1 / 2 < min lamQ muQ := c1
      have c3Q : 2 / 3 < max lamQ muQ := c3
      have c4Q : lamQ ≤ 2 / 3 := c4
      have c1R : 1 / 2 < min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_lt (K := ℝ)).2 c1Q
      have c3R : 2 / 3 < max (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_max]
        simpa using (Rat.cast_lt (K := ℝ)).2 c3Q
      have c4R : lambdaParam c.toGame D.x_s D.w D.z ≤ 2 / 3 := by
        rw [← hlam_cast]; simpa using (Rat.cast_le (K := ℝ)).2 c4Q
      have hlam_lo : 1 / 2 < lambdaParam c.toGame D.x_s D.w D.z :=
        lt_of_lt_of_le c1R (min_le_left _ _)
      have hmu_lo : 2 / 3 < muParam c.toGame D.w D.y_s D.z := by
        rcases max_cases (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;> linarith
      obtain ⟨hyH_v, hyH_eq⟩ := ScaledStrat.mixRat_spec (p := (1 / 2 : ℚ))
        (by norm_num) (by norm_num) hy_v hz_v
      obtain ⟨hwH_v, hwH_br⟩ := hbr1 _ hyH_v.2.2.1
      have hwH_br' : c.toGame.IsBestResponse₁
          (scaledVec (bestRowScaled c.rows c.cols (clearMatA c)
            (ScaledStrat.mixRat c.cols (1 / 2) y_s z)).vec
            (bestRowScaled c.rows c.cols (clearMatA c)
            (ScaledStrat.mixRat c.cols (1 / 2) y_s z)).den)
          (yHat D.y_s D.z) := by
        rwa [hyH_eq, ← hy_eq, ← hz_eq, show mix ((1 / 2 : ℚ) : ℝ) D.y_s D.z = yHat D.y_s D.z by
          rw [yHat_eq]; push_cast; rfl] at hwH_br
      obtain ⟨hr1, hr2, happrox⟩ := improvedCase4Scaled_spec hm hn hD_pos hc.toGame_isNormalized
        hA hBt hδ0 hρ0 hρ1 D hx_v hw_v hwH_v hy_v hz_v hx_eq hy_eq hw_eq hz_eq hwH_br'
        hlam_lo c4R hmu_lo
      exact ⟨hr1, hr2, happrox.mono hbound_eps⟩
    · push Not at c1 c2 c3 c4
      have c1Q : 1 / 2 < min lamQ muQ := c1
      have c2Q : min lamQ muQ < 2 / 3 := c2
      have c4Q : 2 / 3 < lamQ := c4
      have c1R : 1 / 2 < min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_lt (K := ℝ)).2 c1Q
      have c2R : min (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) < 2 / 3 := by
        rw [← hlam_cast, ← hmu_cast, ← Rat.cast_min]
        simpa using (Rat.cast_lt (K := ℝ)).2 c2Q
      have c4R : 2 / 3 < lambdaParam c.toGame D.x_s D.w D.z := by
        rw [← hlam_cast]; simpa using (Rat.cast_lt (K := ℝ)).2 c4Q
      have hmu_lo : 1 / 2 < muParam c.toGame D.w D.y_s D.z :=
        lt_of_lt_of_le c1R (min_le_right _ _)
      have hmu_hi : muParam c.toGame D.w D.y_s D.z ≤ 2 / 3 := by
        rcases min_cases (lambdaParam c.toGame D.x_s D.w D.z)
          (muParam c.toGame D.w D.y_s D.z) with ⟨hm1, _⟩ | ⟨hm1, _⟩ <;> linarith
      obtain ⟨hxH_v, hxH_eq⟩ := ScaledStrat.mixRat_spec (p := (1 / 2 : ℚ))
        (by norm_num) (by norm_num) hx_v hw_v
      obtain ⟨hzH_v, hzH_br⟩ := hbr2 _ hxH_v.2.2.1
      have hzH_br' : c.toGame.swap.IsBestResponse₁
          (scaledVec (bestRowScaled c.cols c.rows (transposeInt c.rows c.cols (clearMatB c))
            (ScaledStrat.mixRat c.rows (1 / 2) x_s w)).vec
            (bestRowScaled c.cols c.rows (transposeInt c.rows c.cols (clearMatB c))
            (ScaledStrat.mixRat c.rows (1 / 2) x_s w)).den)
          (yHat D.swap.y_s D.swap.z) := by
        rw [StationaryDualData.swap_y_s, StationaryDualData.swap_z, yHat_eq]
        rw [hxH_eq, ← hx_eq, ← hw_eq] at hzH_br
        simpa using hzH_br
      obtain ⟨hr1, hr2, happrox⟩ :=
        improvedCase4Scaled_spec hn hm hD_pos hc.toGame_isNormalized.swap
        hA_swap hBt_swap hδ0 hρ0 hρ1 D.swap hy_v hz_v hzH_v hx_v hw_v
        (by simpa using hy_eq) (by simpa using hx_eq) (by simpa using hz_eq) (by simpa using hw_eq)
        hzH_br' (by simpa using hmu_lo) (by simpa using hmu_hi) (by simpa using c4R)
      exact ⟨hr2, hr1, (isApproxNash_swap.1 happrox).mono hbound_eps⟩
  obtain ⟨hr1, hr2, happrox⟩ := hscaled_res
  obtain ⟨hx1, hx2, hx3, hx4⟩ := ScaledStrat.toRatList_spec hr1
  obtain ⟨hy1, hy2, hy3, hy4⟩ := ScaledStrat.toRatList_spec hr2
  have hout_x : out.x = (improvedStrategyScaled c st L).1.toRatList := by
    dsimp only [out, computeApproxNash]; simp [hnormB, st, L, s]
  have hout_y : out.y = (improvedStrategyScaled c st L).2.toRatList := by
    dsimp only [out, computeApproxNash]; simp [hnormB, st, L, s]
  rw [hout_x, hout_y, hx4, hy4]
  exact ⟨hx1, hx2, hx3, hy1, hy2, hy3, happrox⟩

/-- **Fixed-`δ` Correctness of `computeApproxNashFor`** (`main.tex:425–427`):
For any rational `δ > 0` and normalized `BimatrixCode` `c`, `computeApproxNashFor δ c` returns a
valid rational `StrategyPair` inducing a `(1/3 + δ)`-approximate Nash equilibrium of `c.toGame`. -/
theorem computeApproxNashFor_correct {δ : ℚ} (hδ : 0 < δ) {c : BimatrixCode}
    (hc : IsNormalizedCode c) :
    have : Nonempty (Fin c.rows) := ⟨⟨0, hc.rows_pos⟩⟩
    have : Nonempty (Fin c.cols) := ⟨⟨0, hc.cols_pos⟩⟩
    let out := computeApproxNashFor δ c
    out.x.length = c.rows ∧ (∀ q ∈ out.x, 0 ≤ q) ∧ out.x.sum = 1 ∧
    out.y.length = c.cols ∧ (∀ q ∈ out.y, 0 ≤ q) ∧ out.y.sum = 1 ∧
    IsApproxNash c.toGame (1 / 3 + (δ : ℝ))
      (BimatrixCode.strategyVec out.x) (BimatrixCode.strategyVec out.y) := by
  intro _ _ out
  obtain ⟨hx1, hx2, hx3, hy1, hy2, hy3, happrox⟩ := computeApproxNash_correct δ.den hc
  have hinv_le : 1 / ((δ.den : ℝ) + 1) ≤ (δ : ℝ) := by
    have hnum_pos : 0 < δ.num := Rat.num_pos.2 hδ
    have hnum1 : (1 : ℝ) ≤ (δ.num : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ δ.num by omega)
    have hden_pos : (0 : ℝ) < (δ.den : ℝ) := Nat.cast_pos.2 δ.den_pos
    have hδ_eq : (δ : ℝ) = (δ.num : ℝ) / (δ.den : ℝ) := by
      rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [hδ_eq]
    calc 1 / ((δ.den : ℝ) + 1) ≤ 1 / (δ.den : ℝ) :=
          one_div_le_one_div_of_le hden_pos (by linarith)
      _ ≤ (δ.num : ℝ) / (δ.den : ℝ) := div_le_div_of_nonneg_right hnum1 hden_pos.le
  exact ⟨hx1, hx2, hx3, hy1, hy2, hy3, happrox.mono (by linarith)⟩

/-- Unconditional non-vacuity witness for `IsNormalizedCode` on a non-degenerate `2 × 2` rational
Matching Pennies game. -/
theorem nonvacuity_isNormalizedCode :
    ∃ c : BimatrixCode, IsNormalizedCode c ∧ c.rows = 2 ∧ c.cols = 2 := by
  refine ⟨⟨[[1, 0], [0, 1]], [[0, 1], [1, 0]]⟩, ?_, rfl, rfl⟩
  rw [isNormalizedCode_iff_isNormalizedB, isNormalizedB_eq]
  decide

end RationalImprovedConstruction

end Papers.arxiv_2204_11525
