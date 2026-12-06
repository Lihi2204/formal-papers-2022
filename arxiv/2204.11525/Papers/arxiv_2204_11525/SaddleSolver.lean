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

public import Papers.arxiv_2204_11525.IntMatrix
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Masked Integer-Grid Rounded Regret Matching Saddle-Point Solver

This module implements the inner zero-sum saddle-point solver `solveSaddleInt` used by the
executable Tsaknakis–Spirakis descent step. It runs masked integer-grid Rounded Regret Matching
against exact separable pure best responses with fixed rounding grid `K = 2 * (m + n) * T`,
establishing:

* exact length, nonnegativity, sum, support, and bit-length/magnitude invariants at every round
  `t ≤ T` (used directly for `ComputableInPolyTime` state bounds);
* the quadratic positive-regret potential bound `Ψ(R_t) ≤ 32 * (m + n) * t * K^2 * S^2`;
* exact cumulative regret identity and dual minimax lower bound for all pure strategy pairs.

## Main definitions

* `Papers.arxiv_2204_11525.SaddleParam`, `Papers.arxiv_2204_11525.SaddleState`:
  fixed parameters and mutable loop state for the inner solver.
* `Papers.arxiv_2204_11525.saddlePhi`, `Papers.arxiv_2204_11525.saddleDualDist`,
  `Papers.arxiv_2204_11525.saddleRowScores`, `Papers.arxiv_2204_11525.saddleColScores`,
  `Papers.arxiv_2204_11525.saddleStep`, `Papers.arxiv_2204_11525.solveSaddleInt`:
  executable masked integer-grid Rounded Regret Matching.

## Main results

* `Papers.arxiv_2204_11525.solveSaddleInt_iter_inv`,
  `Papers.arxiv_2204_11525.solveSaddleInt_inv`: full reachable-prefix and final invariants.
* `Papers.arxiv_2204_11525.solveSaddleInt_regret_bound`: `4 * s * R_T[a] ≤ T * K * S` when
  `T = 512 * (m + n) * s^2`.
-/

public section

namespace Papers.arxiv_2204_11525

open Cslib Cslib.GameTheory Finset Matrix Mathlib.Tactic.Matrix

section SaddleRegretMatching

/-- Fixed parameters for one invocation of the masked integer-grid Rounded Regret Matching
saddle-point solver on the `ρ`-active constraint sets of `(x, y)`. -/
@[ext]
structure SaddleParam where
  /-- Number of row pure strategies `m`. -/
  m : ℕ
  /-- Number of column pure strategies `n`. -/
  n : ℕ
  /-- Cleared integer row payoff matrix `A_int` (`m × n`). -/
  A : List (List ℤ)
  /-- Cleared integer column payoff matrix `B_int` (`m × n`). -/
  B : List (List ℤ)
  /-- Transpose of `A_int` (`n × m`). -/
  At : List (List ℤ)
  /-- Common grid denominator `L` of the current iterate `(x, y)`. -/
  L : ℤ
  /-- Dual rounding grid denominator `K = 2 * (m + n) * T`. -/
  K : ℤ
  /-- Precomputed `A_int * yNum` (length `m`). -/
  Ay : List ℤ
  /-- Precomputed `B_int * yNum` (length `m`). -/
  By : List ℤ
  /-- Precomputed `xNumᵀ * A_int` (length `n`). -/
  xA : List ℤ
  /-- Precomputed `xNumᵀ * B_int` (length `n`). -/
  xB : List ℤ
  /-- Precomputed `xNumᵀ * A_int * yNum`. -/
  xAy : ℤ
  /-- Precomputed `xNumᵀ * B_int * yNum`. -/
  xBy : ℤ
  /-- Length-`(m + n)` mask indicating `ρ`-active row/column constraints. -/
  active : List Bool
  /-- Guaranteed active fallback index `a0 < m + n` with `active[a0] = true`. -/
  a0 : ℕ
deriving DecidableEq

attribute [nolint defsWithUnderscore] SaddleParam.m SaddleParam.n SaddleParam.A SaddleParam.B
  SaddleParam.At SaddleParam.L SaddleParam.K SaddleParam.Ay SaddleParam.By SaddleParam.xA
  SaddleParam.xB SaddleParam.xAy SaddleParam.xBy SaddleParam.active SaddleParam.a0
  instDecidableEqSaddleParam instDecidableEqSaddleParam.decEq

/-- Mutable state of the masked integer-grid Rounded Regret Matching loop. -/
@[ext]
structure SaddleState where
  /-- Cumulative scaled regret numerators over `K * S` (length `m + n`). -/
  R : List ℤ
  /-- Pure row play counts over rounds `0 .. t - 1` (length `m`). -/
  xCount : List ℤ
  /-- Pure column play counts over rounds `0 .. t - 1` (length `n`). -/
  yCount : List ℤ
  /-- Cumulative dual grid weights over rounds `0 .. t - 1` (length `m + n`). -/
  uSum : List ℤ
  /-- Cumulative zero-sum payoff `∑_{τ < t} v_τ` over `K * S`. -/
  valSum : ℤ
deriving DecidableEq

attribute [nolint defsWithUnderscore] SaddleState.R SaddleState.xCount SaddleState.yCount
  SaddleState.uSum SaddleState.valSum instDecidableEqSaddleState instDecidableEqSaddleState.decEq

/-- Scaled integer payoff `φ_a(k, l) = (D * L^2) * Φ_a(e_k, e_l)` for constraint `a < m + n`
against pure strategy pair `(k, l)`. -/
@[nolint defsWithUnderscore]
def saddlePhi (P : SaddleParam) (k l a : ℕ) : ℤ :=
  if a < P.m then
    P.L * P.L * rowEntry P.A a l - P.L * P.xA.getD l 0 - P.L * P.Ay.getD k 0 + P.xAy
  else
    P.L * P.L * rowEntry P.B k (a - P.m) - P.L * P.By.getD k 0 - P.L * P.xB.getD l 0 + P.xBy

/-- Rounded Regret Matching dual distribution `u_t` on grid `1 / K`, masked to `P.active` and
putting any rounding remainder (or full weight when `Psum = 0`) on the active index `P.a0`. -/
@[nolint defsWithUnderscore]
def saddleDualDist (P : SaddleParam) (R : List ℤ) : List ℤ :=
  let N := P.m + P.n
  let Rpos := (List.range N).map fun a =>
    if P.active.getD a false then max (R.getD a 0) 0 else 0
  let Psum := Rpos.sum
  if Psum ≤ 0 then
    (List.range N).map fun a => if a = P.a0 then P.K else 0
  else
    let q := Rpos.map fun r => (P.K * r) / Psum
    let rem := P.K - q.sum
    (List.range N).map fun a => if a = P.a0 then q.getD a 0 + rem else q.getD a 0

/-- Separable row-player scores for choosing `k < P.m` against dual weights `u`. -/
@[nolint defsWithUnderscore]
def saddleRowScores (P : SaddleParam) (u : List ℤ) : List ℤ :=
  let uI := u.take P.m
  let uJ := u.drop P.m
  let sI := uI.sum
  let sJ := uJ.sum
  (List.range P.m).map fun k =>
    P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) uJ -
      P.L * sI * P.Ay.getD k 0 - P.L * sJ * P.By.getD k 0

/-- Separable column-player scores for choosing `l < P.n` against dual weights `u`. -/
@[nolint defsWithUnderscore]
def saddleColScores (P : SaddleParam) (u : List ℤ) : List ℤ :=
  let uI := u.take P.m
  let uJ := u.drop P.m
  let sI := uI.sum
  let sJ := uJ.sum
  (List.range P.n).map fun l =>
    P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) uI -
      P.L * sI * P.xA.getD l 0 - P.L * sJ * P.xB.getD l 0

/-- One round of masked integer-grid Rounded Regret Matching vs. exact separable pure best
response. -/
@[nolint defsWithUnderscore]
def saddleStep (P : SaddleParam) (st : SaddleState) : SaddleState :=
  let N := P.m + P.n
  let u := saddleDualDist P st.R
  let sI := (u.take P.m).sum
  let sJ := (u.drop P.m).sum
  let rScores := saddleRowScores P u
  let cScores := saddleColScores P u
  let kt := argminIdx rScores
  let lt := argminIdx cScores
  let vt := rScores.getD kt 0 + cScores.getD lt 0 + sI * P.xAy + sJ * P.xBy
  let R' := (List.range N).map fun a =>
    if P.active.getD a false then st.R.getD a 0 + (P.K * saddlePhi P kt lt a - vt) else 0
  let xCount' := (List.range P.m).map fun k => st.xCount.getD k 0 + if k = kt then 1 else 0
  let yCount' := (List.range P.n).map fun l => st.yCount.getD l 0 + if l = lt then 1 else 0
  let uSum' := (List.range N).map fun a => st.uSum.getD a 0 + u.getD a 0
  { R := R', xCount := xCount', yCount := yCount', uSum := uSum', valSum := st.valSum + vt }

/-- Initial state of the inner saddle-point solver (all zeros). -/
@[nolint defsWithUnderscore]
def saddleInit (P : SaddleParam) : SaddleState :=
  { R := List.replicate (P.m + P.n) 0
    xCount := List.replicate P.m 0
    yCount := List.replicate P.n 0
    uSum := List.replicate (P.m + P.n) 0
    valSum := 0 }

/-- Run `T` rounds of masked integer-grid Rounded Regret Matching. -/
@[nolint defsWithUnderscore]
def solveSaddleInt (P : SaddleParam) (T : ℕ) : SaddleState :=
  (saddleStep P)^[T] (saddleInit P)

/-- Total cumulative scaled payoff of constraint `a` evaluated on play counts `(xCount, yCount)`
over `t` rounds. -/
@[nolint defsWithUnderscore]
def saddlePhiCount (P : SaddleParam) (t : ℕ) (xCount yCount : List ℤ) (a : ℕ) : ℤ :=
  if a < P.m then
    P.L * P.L * ListMatrix.dotProduct P.n (P.A.getD a []) yCount -
      P.L * ListMatrix.dotProduct P.n yCount P.xA -
      P.L * ListMatrix.dotProduct P.m xCount P.Ay + (t : ℤ) * P.xAy
  else
    P.L * P.L * ListMatrix.dotProduct P.m xCount
        ((List.range P.m).map fun k => rowEntry P.B k (a - P.m)) -
      P.L * ListMatrix.dotProduct P.m xCount P.By -
      P.L * ListMatrix.dotProduct P.n yCount P.xB + (t : ℤ) * P.xBy

/-- Validity assumptions on `SaddleParam` with common denominator scale `S = D * L^2 > 0`. -/
structure SaddleValidParam (P : SaddleParam) (S : ℤ) : Prop where
  /-- Positive row count. -/
  hm : 0 < P.m
  /-- Positive column count. -/
  hn : 0 < P.n
  /-- Positive strategy grid denominator. -/
  hL : 0 < P.L
  /-- Positive dual grid denominator. -/
  hK : 0 < P.K
  /-- Positive payoff scale `S = D * L^2`. -/
  hS : 0 < S
  /-- `P.At` is the transpose of `P.A` on `P.m × P.n`. -/
  hAt : ∀ i < P.m, ∀ l < P.n, rowEntry P.At l i = rowEntry P.A i l
  /-- Uniform bound `|φ_a(k, l)| ≤ 2 * S` for all pure pairs and constraints. -/
  hPhi : ∀ k < P.m, ∀ l < P.n, ∀ a < P.m + P.n, |saddlePhi P k l a| ≤ 2 * S
  /-- Length of the active mask equals `m + n`. -/
  hActiveLen : P.active.length = P.m + P.n
  /-- Fallback index `a0` is in bounds. -/
  ha0_lt : P.a0 < P.m + P.n
  /-- Fallback index `a0` is active. -/
  ha0_act : P.active.getD P.a0 false = true

/-- Quadratic positive-regret potential `Ψ(R) = ∑_{a < N} (max R[a] 0)^2`. -/
@[nolint defsWithUnderscore]
def saddlePotential (N : ℕ) (R : List ℤ) : ℤ :=
  ((List.range N).map fun a => (max (R.getD a 0) 0) ^ 2).sum

/-- Full inductive invariant preserved by `saddleStep P` for `t ≤ T`. -/
structure SaddleInv (P : SaddleParam) (S : ℤ) (t : ℕ) (st : SaddleState) : Prop where
  /-- `R` has length `m + n`. -/
  hR_len : st.R.length = P.m + P.n
  /-- `xCount` has length `m`. -/
  hx_len : st.xCount.length = P.m
  /-- `yCount` has length `n`. -/
  hy_len : st.yCount.length = P.n
  /-- `uSum` has length `m + n`. -/
  hu_len : st.uSum.length = P.m + P.n
  /-- `xCount` entries are nonnegative. -/
  hx_nn : ∀ a ∈ st.xCount, 0 ≤ a
  /-- `xCount` sums to `t`. -/
  hx_sum : st.xCount.sum = t
  /-- `yCount` entries are nonnegative. -/
  hy_nn : ∀ a ∈ st.yCount, 0 ≤ a
  /-- `yCount` sums to `t`. -/
  hy_sum : st.yCount.sum = t
  /-- `uSum` entries are nonnegative. -/
  hu_nn : ∀ a ∈ st.uSum, 0 ≤ a
  /-- `uSum` sums to `t * K`. -/
  hu_sum : st.uSum.sum = (t : ℤ) * P.K
  /-- `uSum` vanishes outside active constraints. -/
  hu_supp : ∀ a < P.m + P.n, P.active.getD a false = false → st.uSum.getD a 0 = 0
  /-- `R` vanishes outside active constraints. -/
  hR_supp : ∀ a < P.m + P.n, P.active.getD a false = false → st.R.getD a 0 = 0
  /-- Magnitude bound on each regret numerator `|R[a]| ≤ 4 * t * K * S`. -/
  hR_bound : ∀ a < P.m + P.n, |st.R.getD a 0| ≤ 4 * (t : ℤ) * P.K * S
  /-- Magnitude bound on cumulative payoff `|valSum| ≤ 2 * t * K * S`. -/
  hval_bound : |st.valSum| ≤ 2 * (t : ℤ) * P.K * S
  /-- Quadratic potential bound `Ψ(R) ≤ 32 * (m + n) * t * K^2 * S^2`. -/
  hpot : saddlePotential (P.m + P.n) st.R ≤
    32 * ((P.m + P.n : ℕ) : ℤ) * (t : ℤ) * P.K ^ 2 * S ^ 2
  /-- Exact cumulative regret formula on every active constraint. -/
  hR_exact : ∀ a < P.m + P.n, P.active.getD a false = true →
    st.R.getD a 0 = P.K * saddlePhiCount P t st.xCount st.yCount a - st.valSum
  /-- Exact dual minimax lower bound against every pure strategy pair `(k, l)`. -/
  hdual : ∀ k < P.m, ∀ l < P.n,
    st.valSum ≤ ((List.range (P.m + P.n)).map fun a =>
      st.uSum.getD a 0 * saddlePhi P k l a).sum

/-- Equation lemma for `saddlePhi`. -/
theorem saddlePhi_eq (P : SaddleParam) (k l a : ℕ) :
    saddlePhi P k l a =
      if a < P.m then
        P.L * P.L * rowEntry P.A a l - P.L * P.xA.getD l 0 - P.L * P.Ay.getD k 0 + P.xAy
      else
        P.L * P.L * rowEntry P.B k (a - P.m) - P.L * P.By.getD k 0 -
          P.L * P.xB.getD l 0 + P.xBy := by
  cases P; rw [saddlePhi]

/-- Equation lemma for `saddlePhiCount`. -/
theorem saddlePhiCount_eq (P : SaddleParam) (t : ℕ) (xCount yCount : List ℤ) (a : ℕ) :
    saddlePhiCount P t xCount yCount a =
      if a < P.m then
        P.L * P.L * ListMatrix.dotProduct P.n (P.A.getD a []) yCount -
          P.L * ListMatrix.dotProduct P.n yCount P.xA -
          P.L * ListMatrix.dotProduct P.m xCount P.Ay + (t : ℤ) * P.xAy
      else
        P.L * P.L * ListMatrix.dotProduct P.m xCount
            ((List.range P.m).map fun k => rowEntry P.B k (a - P.m)) -
          P.L * ListMatrix.dotProduct P.m xCount P.By -
          P.L * ListMatrix.dotProduct P.n yCount P.xB + (t : ℤ) * P.xBy := by
  rw [saddlePhiCount]

/-- Equation lemma for `saddleDualDist`. -/
theorem saddleDualDist_eq (P : SaddleParam) (R : List ℤ) :
    saddleDualDist P R =
      let N := P.m + P.n
      let Rpos := (List.range N).map fun a =>
        if P.active.getD a false then max (R.getD a 0) 0 else 0
      let Psum := Rpos.sum
      if Psum ≤ 0 then
        (List.range N).map fun a => if a = P.a0 then P.K else 0
      else
        let q := Rpos.map fun r => (P.K * r) / Psum
        let rem := P.K - q.sum
        (List.range N).map fun a => if a = P.a0 then q.getD a 0 + rem else q.getD a 0 := by
  rw [saddleDualDist]

/-- Equation lemma for `saddleInit`. -/
theorem saddleInit_eq (P : SaddleParam) :
    saddleInit P =
      { R := List.replicate (P.m + P.n) 0
        xCount := List.replicate P.m 0
        yCount := List.replicate P.n 0
        uSum := List.replicate (P.m + P.n) 0
        valSum := 0 } := by
  rw [saddleInit]

/-- Equation lemma for `saddleRowScores`. -/
theorem saddleRowScores_eq (P : SaddleParam) (u : List ℤ) :
    saddleRowScores P u =
      (List.range P.m).map fun k =>
        P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m) -
          P.L * (u.take P.m).sum * P.Ay.getD k 0 -
          P.L * (u.drop P.m).sum * P.By.getD k 0 := by
  cases P; rw [saddleRowScores]

/-- Equation lemma for `saddleColScores`. -/
theorem saddleColScores_eq (P : SaddleParam) (u : List ℤ) :
    saddleColScores P u =
      (List.range P.n).map fun l =>
        P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m) -
          P.L * (u.take P.m).sum * P.xA.getD l 0 -
          P.L * (u.drop P.m).sum * P.xB.getD l 0 := by
  cases P; rw [saddleColScores]

/-- Equation lemma for `saddleStep`. -/
theorem saddleStep_eq (P : SaddleParam) (st : SaddleState) :
    saddleStep P st =
      let N := P.m + P.n
      let u := saddleDualDist P st.R
      let sI := (u.take P.m).sum
      let sJ := (u.drop P.m).sum
      let rScores := saddleRowScores P u
      let cScores := saddleColScores P u
      let kt := argminIdx rScores
      let lt := argminIdx cScores
      let vt := rScores.getD kt 0 + cScores.getD lt 0 + sI * P.xAy + sJ * P.xBy
      { R := (List.range N).map fun a =>
          if P.active.getD a false then st.R.getD a 0 + (P.K * saddlePhi P kt lt a - vt) else 0
        xCount := (List.range P.m).map fun k => st.xCount.getD k 0 + if k = kt then 1 else 0
        yCount := (List.range P.n).map fun l => st.yCount.getD l 0 + if l = lt then 1 else 0
        uSum := (List.range N).map fun a => st.uSum.getD a 0 + u.getD a 0
        valSum := st.valSum + vt } := by
  rw [saddleStep]

/-- Equation lemma for `solveSaddleInt`. -/
theorem solveSaddleInt_eq (P : SaddleParam) (T : ℕ) :
    solveSaddleInt P T = (saddleStep P)^[T] (saddleInit P) := by
  rw [solveSaddleInt]

/-- Elementary scalar inequality `(max (r + d) 0)^2 ≤ (max r 0)^2 + 2 * (max r 0) * d + d^2`. -/
private lemma sq_max_add_le (r d : ℤ) :
    (max (r + d) 0) ^ 2 ≤ (max r 0) ^ 2 + 2 * max r 0 * d + d ^ 2 := by
  have hsq : (max r 0) ^ 2 + 2 * max r 0 * d + d ^ 2 = (max r 0 + d) ^ 2 := by ring
  rw [hsq]
  rcases le_total (r + d) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    have h2 : r + d ≤ max r 0 + d := by linarith [le_max_left r 0]
    nlinarith

/-- Key properties of `u = saddleDualDist P R`: length, nonnegativity, sum `K`, support on
`active`, and weighted rounding error bound `∑_a Rpos[a] * (K * φ_a - v) ≤ 4 * N * S * Psum`. -/
private lemma saddleDualDist_props {P : SaddleParam} {S : ℤ} (hP : SaddleValidParam P S)
    (R : List ℤ) :
    let N := P.m + P.n
    let u := saddleDualDist P R
    let Rpos := (List.range N).map fun a =>
      if P.active.getD a false then max (R.getD a 0) 0 else 0
    u.length = N ∧
    (∀ x ∈ u, 0 ≤ x) ∧
    u.sum = P.K ∧
    (∀ a < N, P.active.getD a false = false → u.getD a 0 = 0) ∧
    (∀ (phi : ℕ → ℤ), (∀ a < N, |phi a| ≤ 2 * S) →
      let v := ((List.range N).map fun a => u.getD a 0 * phi a).sum
      ((List.range N).map fun a => Rpos.getD a 0 * (P.K * phi a - v)).sum ≤
        4 * (N : ℤ) * S * Rpos.sum) := by
  intro N u Rpos
  have hRpos_len : Rpos.length = N := by simp [Rpos]
  have hRpos_get : ∀ a < N, Rpos.getD a 0 =
      if P.active.getD a false then max (R.getD a 0) 0 else 0 := fun a ha =>
    getD_map_range N (fun a => if P.active.getD a false then max (R.getD a 0) 0 else 0) 0 ha
  have hRpos_nn : ∀ a < N, 0 ≤ Rpos.getD a 0 := fun a ha => by
    rw [hRpos_get a ha]; split_ifs <;> [exact le_max_right _ _; exact le_rfl]
  have hPsum_nn : 0 ≤ Rpos.sum := by
    rw [list_sum_eq_fin_sum Rpos hRpos_len 0]
    exact Finset.sum_nonneg fun a _ => hRpos_nn a.1 a.2
  by_cases hP0 : Rpos.sum ≤ 0
  · have hu_eq : u = (List.range N).map fun a => if a = P.a0 then P.K else 0 := by
      dsimp only [u, saddleDualDist]
      split_ifs with h
      · rfl
      · exact (h hP0).elim
    have hPsum_eq0 : Rpos.sum = 0 := le_antisymm hP0 hPsum_nn
    have hRpos_zero : ∀ a < N, Rpos.getD a 0 = 0 := fun a ha => by
      have hsum : ∑ i : Fin N, Rpos.getD i.1 0 = 0 := by
        rw [← list_sum_eq_fin_sum Rpos hRpos_len 0]; exact hPsum_eq0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hRpos_nn i.1 i.2)).1 hsum
        ⟨a, ha⟩ (mem_univ _)
    rw [hu_eq]
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, -, rfl⟩
      split_ifs <;> linarith [hP.hK]
    · have hsum := sum_range_update_add N P.a0 hP.ha0_lt (fun _ => (0 : ℤ)) P.K
      simpa only [zero_add, List.map_const', List.sum_replicate, smul_zero] using hsum
    · intro a ha hact
      rw [getD_map_range N _ 0 ha]
      have hne : a ≠ P.a0 := fun h => by subst h; rw [hP.ha0_act] at hact; cases hact
      simp [hne]
    · intro phi _ v
      rw [hPsum_eq0, mul_zero, List.sum_map_range]
      have hz : (∑ a : Fin N, Rpos.getD a.1 0 * (P.K * phi a.1 - v)) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [hRpos_zero a.1 a.2, zero_mul]
      rw [hz]
  · push Not at hP0
    set Psum := Rpos.sum
    set q := Rpos.map fun r => (P.K * r) / Psum
    set rem := P.K - q.sum
    have hu_eq : u = (List.range N).map fun a =>
        if a = P.a0 then q.getD a 0 + rem else q.getD a 0 := by
      dsimp only [u, saddleDualDist]
      split_ifs with h
      · exact (not_le.2 hP0 h).elim
      · rfl
    have hq_len : q.length = N := by simp [q, hRpos_len]
    have hq_get : ∀ a < N, q.getD a 0 = (P.K * Rpos.getD a 0) / Psum := fun a ha => by
      exact getD_map_of_lt Rpos (fun r => (P.K * r) / Psum) 0 0 (hRpos_len.symm ▸ ha)
    have hq_nn : ∀ a < N, 0 ≤ q.getD a 0 := fun a ha => by
      rw [hq_get a ha]
      exact Int.ediv_nonneg (mul_nonneg hP.hK.le (hRpos_nn a ha)) hP0.le
    have hq_mul_le : ∀ a < N, Psum * q.getD a 0 ≤ P.K * Rpos.getD a 0 := fun a ha => by
      rw [hq_get a ha, mul_comm]
      exact Int.ediv_mul_le _ hP0.ne'
    have hq_lt : ∀ a < N, P.K * Rpos.getD a 0 - Psum * q.getD a 0 < Psum := fun a ha => by
      rw [hq_get a ha]
      have hmod := Int.emod_lt_of_pos (P.K * Rpos.getD a 0) hP0
      have hdiv := Int.mul_ediv_add_emod (P.K * Rpos.getD a 0) Psum
      linarith
    have hrem_nn : 0 ≤ rem := by
      have hsum_le : Psum * q.sum ≤ P.K * Psum := by
        rw [list_sum_eq_fin_sum q hq_len 0, Finset.mul_sum]
        calc ∑ a : Fin N, Psum * q.getD a.1 0
            ≤ ∑ a : Fin N, P.K * Rpos.getD a.1 0 :=
              Finset.sum_le_sum fun a _ => hq_mul_le a.1 a.2
          _ = P.K * ∑ a : Fin N, Rpos.getD a.1 0 := by rw [← Finset.mul_sum]
          _ = P.K * Psum := by rw [← list_sum_eq_fin_sum Rpos hRpos_len 0]
      have : q.sum ≤ P.K := by nlinarith
      linarith
    have hu_sum : u.sum = P.K := by
      rw [hu_eq, sum_range_update_add N P.a0 hP.ha0_lt (fun a => q.getD a 0) rem,
        List.sum_map_range, ← list_sum_eq_fin_sum q hq_len 0]
      linarith
    have hu_len : u.length = N := by rw [hu_eq]; simp
    have hu_get : ∀ a < N, u.getD a 0 =
        if a = P.a0 then q.getD a 0 + rem else q.getD a 0 := fun a ha => by
      rw [hu_eq]; exact getD_map_range N _ 0 ha
    refine ⟨hu_len, ?_, hu_sum, ?_, ?_⟩
    · intro x hx
      rw [hu_eq] at hx
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨a, ha, rfl⟩
      split_ifs <;> linarith [hq_nn a ha]
    · intro a ha hact
      rw [hu_get a ha]
      have hne : a ≠ P.a0 := fun h => by subst h; rw [hP.ha0_act] at hact; cases hact
      simp only [hne, ↓reduceIte, hq_get a ha, hRpos_get a ha, hact, Bool.false_eq_true, mul_zero,
        Int.zero_ediv]
    · intro phi hphi v
      let e : Fin N → ℤ := fun a => P.K * Rpos.getD a.1 0 - Psum * u.getD a.1 0
      have he_sum : ∑ a : Fin N, e a = 0 := by
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [← list_sum_eq_fin_sum Rpos hRpos_len 0, ← list_sum_eq_fin_sum u hu_len 0, hu_sum]
        ring
      have he_ne_nn : ∀ a : Fin N, a.1 ≠ P.a0 → 0 ≤ e a ∧ e a ≤ Psum := fun a hne => by
        simp only [e, hu_get a.1 a.2, hne, ↓reduceIte]
        exact ⟨by linarith [hq_mul_le a.1 a.2], by linarith [hq_lt a.1 a.2]⟩
      have he_abs_sum : ∑ a : Fin N, |e a| ≤ 2 * (N : ℤ) * Psum := by
        let a0F : Fin N := ⟨P.a0, hP.ha0_lt⟩
        have hsum_rest : ∑ a ∈ univ.erase a0F, e a ≤ (N : ℤ) * Psum := by
          calc ∑ a ∈ univ.erase a0F, e a
              ≤ ∑ _a ∈ univ.erase a0F, Psum :=
                Finset.sum_le_sum fun a ha => (he_ne_nn a (fun h =>
                  (mem_erase.1 ha).1 (Fin.ext h))).2
            _ = ((univ.erase a0F).card : ℤ) * Psum := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℤ) * Psum := by
                have hcard : (univ.erase a0F).card ≤ N := by simp
                exact mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hcard) hP0.le
        have hsum_rest_nn : 0 ≤ ∑ a ∈ univ.erase a0F, e a :=
          Finset.sum_nonneg fun a ha => (he_ne_nn a (fun h =>
            (mem_erase.1 ha).1 (Fin.ext h))).1
        have he0 : e a0F = -(∑ a ∈ univ.erase a0F, e a) := by
          have hadd := Finset.add_sum_erase univ e (mem_univ a0F)
          linarith
        have hsplit := Finset.add_sum_erase univ (fun a => |e a|) (mem_univ a0F)
        have habs_rest : ∑ a ∈ univ.erase a0F, |e a| = ∑ a ∈ univ.erase a0F, e a :=
          Finset.sum_congr rfl fun a ha =>
            abs_of_nonneg (he_ne_nn a (fun h => (mem_erase.1 ha).1 (Fin.ext h))).1
        have habs0 : |e a0F| = ∑ a ∈ univ.erase a0F, e a := by
          rw [he0, abs_neg, abs_of_nonneg hsum_rest_nn]
        linarith
      have hK_mul :
          P.K * ((List.range N).map fun a => Rpos.getD a 0 * (P.K * phi a - v)).sum ≤
            P.K * (4 * (N : ℤ) * S * Psum) := by
        rw [List.sum_map_range, Finset.mul_sum]
        have hrew :
            (∑ a : Fin N, P.K * (Rpos.getD a.1 0 * (P.K * phi a.1 - v))) =
              Psum * (P.K * (∑ a : Fin N, u.getD a.1 0 * phi a.1) -
                (∑ a : Fin N, u.getD a.1 0) * v) +
              P.K * (∑ a : Fin N, e a * phi a.1) - (∑ a : Fin N, e a) * v := by
          simp only [e, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        have hv_eq : ∑ a : Fin N, u.getD a.1 0 * phi a.1 = v := by
          dsimp only [v]; rw [List.sum_map_range]
        have hu_fin_sum : ∑ a : Fin N, u.getD a.1 0 = P.K := by
          rw [← list_sum_eq_fin_sum u hu_len 0]; exact hu_sum
        rw [hrew, hv_eq, hu_fin_sum, he_sum, sub_self, mul_zero, zero_mul, zero_add, sub_zero]
        have hterm : ∑ a : Fin N, e a * phi a.1 ≤ 4 * (N : ℤ) * S * Psum := by
          calc ∑ a : Fin N, e a * phi a.1
              ≤ ∑ a : Fin N, |e a| * (2 * S) := Finset.sum_le_sum fun a _ => by
                have h1 : e a * phi a.1 ≤ |e a * phi a.1| := le_abs_self _
                rw [abs_mul] at h1
                exact h1.trans (mul_le_mul_of_nonneg_left (hphi a.1 a.2) (abs_nonneg _))
            _ = (∑ a : Fin N, |e a|) * (2 * S) := by rw [← Finset.sum_mul]
            _ ≤ (2 * (N : ℤ) * Psum) * (2 * S) :=
                mul_le_mul_of_nonneg_right he_abs_sum (by linarith [hP.hS])
            _ = 4 * (N : ℤ) * S * Psum := by ring
        exact mul_le_mul_of_nonneg_left hterm hP.hK.le
      nlinarith [hP.hK]

/-- Exact separability identity: `rowScore(u, k) + colScore(u, l) + constScore(u)` equals
`∑_{a < m + n} u[a] * φ_a(k, l)`. -/
private lemma saddle_separable_eq {P : SaddleParam} {S : ℤ} (hP : SaddleValidParam P S)
    {u : List ℤ} (hu_len : u.length = P.m + P.n) {k l : ℕ} (hk : k < P.m) (hl : l < P.n) :
    (saddleRowScores P u).getD k 0 + (saddleColScores P u).getD l 0 +
        (u.take P.m).sum * P.xAy + (u.drop P.m).sum * P.xBy =
      ((List.range (P.m + P.n)).map fun a => u.getD a 0 * saddlePhi P k l a).sum := by
  have htake_len : (u.take P.m).length = P.m := by simp [hu_len]
  have hdrop_len : (u.drop P.m).length = P.n := by simp [hu_len]
  have htake_get : ∀ i < P.m, (u.take P.m).getD i 0 = u.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_take,
      List.getD_eq_getElem _ _ (by omega)]
  have hdrop_get : ∀ j < P.n, (u.drop P.m).getD j 0 = u.getD (P.m + j) 0 := fun j hj => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getElem_drop,
      List.getD_eq_getElem _ _ (by omega)]
  rw [saddleRowScores, saddleColScores, getD_map_range _ _ 0 hk, getD_map_range _ _ 0 hl]
  rw [List.range_add, List.map_append, List.sum_append, List.map_map,
    List.sum_map_range, List.sum_map_range]
  have hI :
      (∑ i : Fin P.m, u.getD i.1 0 * saddlePhi P k l i.1) =
        P.L * P.L * ListMatrix.dotProduct P.m (P.At.getD l []) (u.take P.m) -
          P.L * (u.take P.m).sum * P.xA.getD l 0 -
          P.L * (u.take P.m).sum * P.Ay.getD k 0 + (u.take P.m).sum * P.xAy := by
    rw [dotProduct_eq_fin_sum, list_sum_eq_fin_sum (u.take P.m) htake_len 0]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hre : (P.At.getD l []).getD i.1 0 = rowEntry P.A i.1 l := hP.hAt i.1 i.2 l hl
    simp only [saddlePhi, i.2, ↓reduceIte, htake_get i.1 i.2, hre]
    ring
  have hJ :
      (∑ j : Fin P.n, u.getD (P.m + j.1) 0 * saddlePhi P k l (P.m + j.1)) =
        P.L * P.L * ListMatrix.dotProduct P.n (P.B.getD k []) (u.drop P.m) -
          P.L * (u.drop P.m).sum * P.By.getD k 0 -
          P.L * (u.drop P.m).sum * P.xB.getD l 0 + (u.drop P.m).sum * P.xBy := by
    rw [dotProduct_eq_fin_sum, list_sum_eq_fin_sum (u.drop P.m) hdrop_len 0]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hnot : ¬ (P.m + j.1 < P.m) := by omega
    have hre : (P.B.getD k []).getD j.1 0 = rowEntry P.B k j.1 := rfl
    simp only [saddlePhi, hnot, ↓reduceIte, Nat.add_sub_cancel_left, hdrop_get j.1 j.2, hre]
    ring
  simp only [Function.comp_def] at *
  rw [hI, hJ]
  ring

/-- Helper: adding `1` at `idx < len` shifts a dot product with `w` by `w.getD idx 0`. -/
private lemma dotProduct_inc_right (len idx : ℕ) (hidx : idx < len) (v w : List ℤ) :
    ListMatrix.dotProduct len ((List.range len).map fun i => v.getD i 0 + if i = idx then 1 else 0)
      w = ListMatrix.dotProduct len v w + w.getD idx 0 := by
  rw [dotProduct_eq_fin_sum, dotProduct_eq_fin_sum]
  have hstep :
      (∑ i : Fin len,
        (((List.range len).map fun i => v.getD i 0 + if i = idx then 1 else 0).getD i.1 0) *
          w.getD i.1 0) =
      (∑ i : Fin len, v.getD i.1 0 * w.getD i.1 0) +
        ∑ i : Fin len, if i.1 = idx then w.getD i.1 0 else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getD_map_range _ _ 0 i.2]
    split_ifs <;> ring
  rw [hstep]
  congr 1
  rw [Finset.sum_eq_single (⟨idx, hidx⟩ : Fin len)]
  · simp
  · intro i _ hne
    have : i.1 ≠ idx := fun h => hne (Fin.ext h)
    simp [this]
  · intro h; exact (h (mem_univ _)).elim

/-- Helper: adding `1` at `idx < len` on the right argument of `dotProduct`. -/
private lemma dotProduct_inc_left (len idx : ℕ) (hidx : idx < len) (w v : List ℤ) :
    ListMatrix.dotProduct len w
      ((List.range len).map fun i => v.getD i 0 + if i = idx then 1 else 0) =
      ListMatrix.dotProduct len w v + w.getD idx 0 := by
  have hcomm : ∀ a b : List ℤ, ListMatrix.dotProduct len a b = ListMatrix.dotProduct len b a := by
    intro a b
    rw [dotProduct_eq_fin_sum, dotProduct_eq_fin_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hcomm, dotProduct_inc_right len idx hidx v w, hcomm]

/-- Step update of `saddlePhiCount` when incrementing `xCount[kt]` and `yCount[lt]`. -/
private lemma saddlePhiCount_step (P : SaddleParam) (t kt lt a : ℕ)
    (hkt : kt < P.m) (hlt : lt < P.n) (xCount yCount : List ℤ) :
    let xCount' := (List.range P.m).map fun k => xCount.getD k 0 + if k = kt then 1 else 0
    let yCount' := (List.range P.n).map fun l => yCount.getD l 0 + if l = lt then 1 else 0
    saddlePhiCount P (t + 1) xCount' yCount' a =
      saddlePhiCount P t xCount yCount a + saddlePhi P kt lt a := by
  dsimp only [saddlePhiCount, saddlePhi]
  split_ifs with ha
  · rw [dotProduct_inc_left P.n lt hlt _ yCount,
      dotProduct_inc_right P.n lt hlt yCount P.xA,
      dotProduct_inc_right P.m kt hkt xCount P.Ay]
    have hre : (P.A.getD a []).getD lt 0 = rowEntry P.A a lt := rfl
    rw [hre]
    push_cast
    ring
  · rw [dotProduct_inc_right P.m kt hkt xCount _,
      dotProduct_inc_right P.m kt hkt xCount P.By,
      dotProduct_inc_right P.n lt hlt yCount P.xB,
      getD_map_range P.m (fun k => rowEntry P.B k (a - P.m)) 0 hkt]
    push_cast
    ring

/-- Base case: `saddleInit P` satisfies `SaddleInv P S 0`. -/
private lemma saddleInit_inv {P : SaddleParam} {S : ℤ} (_hP : SaddleValidParam P S) :
    SaddleInv P S 0 (saddleInit P) where
  hR_len := by simp [saddleInit]
  hx_len := by simp [saddleInit]
  hy_len := by simp [saddleInit]
  hu_len := by simp [saddleInit]
  hx_nn := by simp [saddleInit]
  hx_sum := by simp [saddleInit]
  hy_nn := by simp [saddleInit]
  hy_sum := by simp [saddleInit]
  hu_nn := by simp [saddleInit]
  hu_sum := by simp [saddleInit]
  hu_supp := fun a ha _ => getD_replicate _ 0 0 ha
  hR_supp := fun a ha _ => getD_replicate _ 0 0 ha
  hR_bound := fun a ha => by rw [saddleInit, getD_replicate _ 0 0 ha]; simp
  hval_bound := by simp [saddleInit]
  hpot := by
    simp only [saddlePotential, saddleInit, List.sum_map_range, Nat.cast_zero, mul_zero, zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_)
    rw [getD_replicate _ 0 0 a.2]; simp
  hR_exact := fun a ha _ => by
    dsimp only [saddleInit]
    rw [getD_replicate _ 0 0 ha, sub_zero, saddlePhiCount]
    have hz1 : ∀ l : Fin P.n, (List.replicate P.n (0 : ℤ)).getD l.1 0 = 0 := fun l =>
      getD_replicate _ 0 0 l.2
    have hz2 : ∀ k : Fin P.m, (List.replicate P.m (0 : ℤ)).getD k.1 0 = 0 := fun k =>
      getD_replicate _ 0 0 k.2
    split_ifs <;>
      simp only [dotProduct_eq_fin_sum, hz1, hz2, mul_zero, zero_mul, Finset.sum_const_zero,
        Nat.cast_zero, sub_zero, add_zero]
  hdual := fun _ _ _ _ => by
    simp only [saddleInit, List.sum_map_range]
    refine le_of_eq (Finset.sum_eq_zero fun a _ => ?_).symm
    rw [getD_replicate _ 0 0 a.2, zero_mul]

/-- Inductive step: `saddleStep P` preserves `SaddleInv` for every `t < T` when
`P.K = 2 * (P.m + P.n) * T`. -/
private lemma saddleStep_inv {P : SaddleParam} {S : ℤ} {T t : ℕ}
    (hP : SaddleValidParam P S) (hK_eq : P.K = 2 * ((P.m + P.n : ℕ) : ℤ) * (T : ℤ))
    (ht : t < T) {st : SaddleState} (hst : SaddleInv P S t st) :
    SaddleInv P S (t + 1) (saddleStep P st) := by
  set N := P.m + P.n
  set u := saddleDualDist P st.R
  set rScores := saddleRowScores P u
  set cScores := saddleColScores P u
  set kt := argminIdx rScores
  set lt := argminIdx cScores
  set vt := rScores.getD kt 0 + cScores.getD lt 0 +
    (u.take P.m).sum * P.xAy + (u.drop P.m).sum * P.xBy
  obtain ⟨hu_len, hu_nn, hu_sum, hu_supp, hRpos_dot⟩ := saddleDualDist_props hP st.R
  have hr_len : rScores.length = P.m := by simp [rScores, saddleRowScores]
  have hc_len : cScores.length = P.n := by simp [cScores, saddleColScores]
  have hkt : kt < P.m := hr_len ▸ argminIdx_lt (by rw [hr_len]; exact hP.hm)
  have hlt : lt < P.n := hc_len ▸ argminIdx_lt (by rw [hc_len]; exact hP.hn)
  have hvt_eq : vt = ((List.range N).map fun a => u.getD a 0 * saddlePhi P kt lt a).sum :=
    saddle_separable_eq hP hu_len hkt hlt
  have hvt_le : ∀ k < P.m, ∀ l < P.n,
      vt ≤ ((List.range N).map fun a => u.getD a 0 * saddlePhi P k l a).sum := fun k hk l hl => by
    rw [← saddle_separable_eq hP hu_len hk hl]
    have h1 := getD_argminIdx_le (l := rScores) (hr_len.symm ▸ hk)
    have h2 := getD_argminIdx_le (l := cScores) (hc_len.symm ▸ hl)
    linarith
  have hvt_abs : |vt| ≤ 2 * P.K * S := by
    rw [hvt_eq, List.sum_map_range]
    calc |∑ a : Fin N, u.getD a.1 0 * saddlePhi P kt lt a.1|
        ≤ ∑ a : Fin N, |u.getD a.1 0 * saddlePhi P kt lt a.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin N, u.getD a.1 0 * (2 * S) := Finset.sum_le_sum fun a _ => by
          have hu0 : 0 ≤ u.getD a.1 0 := hu_nn _ (getD_mem_of_lt (hu_len.symm ▸ a.2) 0)
          rw [abs_mul, abs_of_nonneg hu0]
          exact mul_le_mul_of_nonneg_left (hP.hPhi kt hkt lt hlt a.1 a.2) hu0
      _ = (∑ a : Fin N, u.getD a.1 0) * (2 * S) := by rw [← Finset.sum_mul]
      _ = 2 * P.K * S := by rw [← list_sum_eq_fin_sum u hu_len 0, hu_sum]; ring
  have hd_abs : ∀ a < N, |P.K * saddlePhi P kt lt a - vt| ≤ 4 * P.K * S := fun a ha => by
    have h1 : |P.K * saddlePhi P kt lt a| ≤ 2 * P.K * S := by
      rw [abs_mul, abs_of_nonneg hP.hK.le]
      have := mul_le_mul_of_nonneg_left (hP.hPhi kt hkt lt hlt a ha) hP.hK.le
      linarith
    have htri := abs_sub (P.K * saddlePhi P kt lt a) vt
    linarith
  have hR'_get : ∀ a < N, (saddleStep P st).R.getD a 0 =
      if P.active.getD a false then
        st.R.getD a 0 + (P.K * saddlePhi P kt lt a - vt)
      else 0 := fun a ha => by
    dsimp only [saddleStep]
    exact getD_map_range N _ 0 ha
  have huSum'_get : ∀ a < N, (saddleStep P st).uSum.getD a 0 =
      st.uSum.getD a 0 + u.getD a 0 := fun a ha => by
    dsimp only [saddleStep]
    exact getD_map_range N _ 0 ha
  have hpot_step :
      saddlePotential N (saddleStep P st).R ≤
        32 * (N : ℤ) * ((t + 1 : ℕ) : ℤ) * P.K ^ 2 * S ^ 2 := by
    set Rpos := (List.range N).map fun a =>
      if P.active.getD a false then max (st.R.getD a 0) 0 else 0
    have hRpos_get : ∀ a < N, Rpos.getD a 0 = max (st.R.getD a 0) 0 := fun a ha => by
      dsimp only [Rpos]
      rw [getD_map_range N _ 0 ha]
      cases hact : P.active.getD a false
      · rw [hst.hR_supp a ha hact]; simp
      · rfl
    have hPsum_le : Rpos.sum ≤ 4 * (N : ℤ) * (T : ℤ) * P.K * S := by
      have hRpos_len : Rpos.length = N := by simp [Rpos]
      rw [list_sum_eq_fin_sum Rpos hRpos_len 0]
      calc ∑ a : Fin N, Rpos.getD a.1 0
          ≤ ∑ _a : Fin N, 4 * (T : ℤ) * P.K * S := Finset.sum_le_sum fun a _ => by
            rw [hRpos_get a.1 a.2]
            have hle : max (st.R.getD a.1 0) 0 ≤ |st.R.getD a.1 0| :=
              max_le (le_abs_self _) (abs_nonneg _)
            have : (t : ℤ) ≤ (T : ℤ) := Int.ofNat_le.2 ht.le
            have hKS : 0 ≤ P.K * S := mul_nonneg hP.hK.le hP.hS.le
            nlinarith [hst.hR_bound a.1 a.2]
        _ = 4 * (N : ℤ) * (T : ℤ) * P.K * S := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hcross :
        ((List.range N).map fun a =>
          Rpos.getD a 0 * (P.K * saddlePhi P kt lt a - vt)).sum ≤
          8 * (N : ℤ) * P.K ^ 2 * S ^ 2 := by
      have h1 := hRpos_dot (fun a => saddlePhi P kt lt a) (fun a ha => hP.hPhi kt hkt lt hlt a ha)
      rw [← hvt_eq] at h1
      have h2 : 4 * (N : ℤ) * S * Rpos.sum ≤
          4 * (N : ℤ) * S * (4 * (N : ℤ) * (T : ℤ) * P.K * S) :=
        mul_le_mul_of_nonneg_left hPsum_le (by positivity [hP.hS.le])
      have h3 : 4 * (N : ℤ) * S * (4 * (N : ℤ) * (T : ℤ) * P.K * S) =
          8 * (N : ℤ) * P.K ^ 2 * S ^ 2 := by
        rw [hK_eq]; ring
      linarith
    have hstep_sum :
        saddlePotential N (saddleStep P st).R ≤
          saddlePotential N st.R +
            2 * ((List.range N).map fun a =>
              Rpos.getD a 0 * (P.K * saddlePhi P kt lt a - vt)).sum +
            16 * (N : ℤ) * P.K ^ 2 * S ^ 2 := by
      simp only [saddlePotential, List.sum_map_range, Finset.mul_sum]
      have h16 : 16 * (N : ℤ) * P.K ^ 2 * S ^ 2 =
          ∑ _a : Fin N, (4 * P.K * S) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [h16, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [hR'_get a.1 a.2, hRpos_get a.1 a.2]
      cases hact : P.active.getD a.1 false
      · simp only [Bool.false_eq_true, ↓reduceIte, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        rw [hst.hR_supp a.1 a.2 hact]
        simp only [max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
          mul_zero, add_zero]
        positivity
      · simp only [↓reduceIte]
        have hsq := sq_max_add_le (st.R.getD a.1 0) (P.K * saddlePhi P kt lt a.1 - vt)
        have hd2 : (P.K * saddlePhi P kt lt a.1 - vt) ^ 2 ≤ (4 * P.K * S) ^ 2 := by
          have habs := hd_abs a.1 a.2
          rw [← sq_abs (P.K * saddlePhi P kt lt a.1 - vt)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith
    have hpot_old := hst.hpot
    push_cast
    linarith
  refine
    { hR_len := by simp [saddleStep]
      hx_len := by simp [saddleStep]
      hy_len := by simp [saddleStep]
      hu_len := by simp [saddleStep]
      hx_nn := fun a ha => by
        simp only [saddleStep, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨k, hk, rfl⟩
        have h0 := hst.hx_nn _ (getD_mem_of_lt (hst.hx_len.symm ▸ hk) 0)
        split_ifs <;> linarith
      hx_sum := by
        dsimp only [saddleStep]
        have hfn : (fun k => st.xCount.getD k 0 + if k = kt then (1 : ℤ) else 0) =
            (fun k => if k = kt then st.xCount.getD k 0 + 1 else st.xCount.getD k 0) := by
          funext k; split_ifs <;> ring
        change ((List.range P.m).map fun k => st.xCount.getD k 0 + if k = kt then 1 else 0).sum = _
        rw [hfn, sum_range_update_add P.m kt hkt (fun k => st.xCount.getD k 0) 1,
          List.sum_map_range, ← list_sum_eq_fin_sum st.xCount hst.hx_len 0, hst.hx_sum]
        push_cast; ring
      hy_nn := fun a ha => by
        simp only [saddleStep, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨l, hl, rfl⟩
        have h0 := hst.hy_nn _ (getD_mem_of_lt (hst.hy_len.symm ▸ hl) 0)
        split_ifs <;> linarith
      hy_sum := by
        dsimp only [saddleStep]
        have hfn : (fun l => st.yCount.getD l 0 + if l = lt then (1 : ℤ) else 0) =
            (fun l => if l = lt then st.yCount.getD l 0 + 1 else st.yCount.getD l 0) := by
          funext l; split_ifs <;> ring
        change ((List.range P.n).map fun l => st.yCount.getD l 0 + if l = lt then 1 else 0).sum = _
        rw [hfn, sum_range_update_add P.n lt hlt (fun l => st.yCount.getD l 0) 1,
          List.sum_map_range, ← list_sum_eq_fin_sum st.yCount hst.hy_len 0, hst.hy_sum]
        push_cast; ring
      hu_nn := fun a ha => by
        simp only [saddleStep, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨idx, hidx, rfl⟩
        have h1 := hst.hu_nn _ (getD_mem_of_lt (hst.hu_len.symm ▸ hidx) 0)
        have h2 := hu_nn _ (getD_mem_of_lt (hu_len.symm ▸ hidx) 0)
        linarith
      hu_sum := by
        dsimp only [saddleStep]
        rw [List.sum_map_range, Finset.sum_add_distrib,
          ← list_sum_eq_fin_sum st.uSum hst.hu_len 0, ← list_sum_eq_fin_sum u hu_len 0,
          hst.hu_sum, hu_sum]
        push_cast; ring
      hu_supp := fun a ha hact => by
        rw [huSum'_get a ha, hst.hu_supp a ha hact, hu_supp a ha hact, add_zero]
      hR_supp := fun a ha hact => by
        rw [hR'_get a ha, hact]; rfl
      hR_bound := fun a ha => by
        rw [hR'_get a ha]
        split_ifs
        · have htri := abs_add_le (st.R.getD a 0) (P.K * saddlePhi P kt lt a - vt)
          have h1 := hst.hR_bound a ha
          have h2 := hd_abs a ha
          push_cast; linarith
        · simp only [abs_zero]; positivity [hP.hK.le, hP.hS.le]
      hval_bound := by
        dsimp only [saddleStep]
        have htri := abs_add_le st.valSum vt
        have h1 := hst.hval_bound
        push_cast; linarith
      hpot := hpot_step
      hR_exact := fun a ha hact => by
        rw [hR'_get a ha]
        simp only [hact, ↓reduceIte]
        change st.R.getD a 0 + (P.K * saddlePhi P kt lt a - vt) =
          P.K * saddlePhiCount P (t + 1)
            ((List.range P.m).map fun k => st.xCount.getD k 0 + if k = kt then 1 else 0)
            ((List.range P.n).map fun l => st.yCount.getD l 0 + if l = lt then 1 else 0) a -
          (st.valSum + vt)
        rw [hst.hR_exact a ha hact, saddlePhiCount_step P t kt lt a hkt hlt st.xCount st.yCount]
        ring
      hdual := fun k hk l hl => by
        have hsum_add :
            ((List.range N).map fun a => (saddleStep P st).uSum.getD a 0 * saddlePhi P k l a).sum =
            ((List.range N).map fun a => st.uSum.getD a 0 * saddlePhi P k l a).sum +
              ((List.range N).map fun a => u.getD a 0 * saddlePhi P k l a).sum := by
          rw [List.sum_map_range, List.sum_map_range, List.sum_map_range, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [huSum'_get a.1 a.2]
          ring
        rw [hsum_add]
        change st.valSum + vt ≤ _
        linarith [hst.hdual k hk l hl, hvt_le k hk l hl] }

/-- Reachable-prefix invariant for `solveSaddleInt`: holds at EVERY iteration `t ≤ T` (giving
both the final saddle-point correctness and intermediate state bounds for `Complexity.lean`). -/
theorem solveSaddleInt_iter_inv {P : SaddleParam} {S : ℤ} {T : ℕ}
    (hP : SaddleValidParam P S) (hK_eq : P.K = 2 * ((P.m + P.n : ℕ) : ℤ) * (T : ℤ)) :
    ∀ t ≤ T, SaddleInv P S t ((saddleStep P)^[t] (saddleInit P)) := by
  intro t ht
  induction t with
  | zero => exact saddleInit_inv hP
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact saddleStep_inv hP hK_eq (by omega) (ih (by omega))

/-- Final invariant at `t = T` for `solveSaddleInt P T`. -/
theorem solveSaddleInt_inv {P : SaddleParam} {S : ℤ} {T : ℕ}
    (hP : SaddleValidParam P S) (hK_eq : P.K = 2 * ((P.m + P.n : ℕ) : ℤ) * (T : ℤ)) :
    SaddleInv P S T (solveSaddleInt P T) :=
  solveSaddleInt_iter_inv hP hK_eq T le_rfl

/-- Pure algebraic extraction of the per-coordinate regret bound from the potential bound. -/
private lemma regret_bound_of_pot {N s T : ℕ} {K S : ℤ} {R : List ℤ}
    (hK : 0 < K) (hS : 0 < S) (hT_eq : T = 512 * N * s ^ 2)
    (hpot : saddlePotential N R ≤ 32 * (N : ℤ) * (T : ℤ) * K ^ 2 * S ^ 2)
    {a : ℕ} (ha : a < N) :
    4 * (s : ℤ) * R.getD a 0 ≤ (T : ℤ) * K * S := by
  have hterm_le : (max (R.getD a 0) 0) ^ 2 ≤ saddlePotential N R := by
    rw [saddlePotential, List.sum_map_range]
    have hsplit := Finset.add_sum_erase (univ : Finset (Fin N))
      (fun i : Fin N => (max (R.getD i.1 0) 0) ^ 2) (mem_univ (⟨a, ha⟩ : Fin N))
    have hnn : 0 ≤ ∑ i ∈ (univ : Finset (Fin N)).erase ⟨a, ha⟩, (max (R.getD i.1 0) 0) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hsq : (4 * (s : ℤ) * max (R.getD a 0) 0) ^ 2 ≤ ((T : ℤ) * K * S) ^ 2 := by
    have h32 : 16 * (s : ℤ) ^ 2 * (32 * (N : ℤ) * (T : ℤ) * K ^ 2 * S ^ 2) =
        ((T : ℤ) * K * S) ^ 2 := by
      have hTcast : (T : ℤ) = 512 * (N : ℤ) * (s : ℤ) ^ 2 := by exact_mod_cast hT_eq
      rw [hTcast]; ring
    have hmul : 16 * (s : ℤ) ^ 2 * (max (R.getD a 0) 0) ^ 2 ≤
        16 * (s : ℤ) ^ 2 * (32 * (N : ℤ) * (T : ℤ) * K ^ 2 * S ^ 2) :=
      mul_le_mul_of_nonneg_left (hterm_le.trans hpot) (by positivity)
    calc (4 * (s : ℤ) * max (R.getD a 0) 0) ^ 2
        = 16 * (s : ℤ) ^ 2 * (max (R.getD a 0) 0) ^ 2 := by ring
      _ ≤ ((T : ℤ) * K * S) ^ 2 := by linarith
  have hrhs_nn : 0 ≤ (T : ℤ) * K * S := by positivity
  have hlin : 4 * (s : ℤ) * max (R.getD a 0) 0 ≤ (T : ℤ) * K * S := by
    nlinarith [le_max_right (R.getD a 0) 0]
  have hle_max : 4 * (s : ℤ) * R.getD a 0 ≤ 4 * (s : ℤ) * max (R.getD a 0) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
  exact hle_max.trans hlin

/-- Regret upper bound from the quadratic potential: when `T = 512 * (P.m + P.n) * s^2`,
every constraint satisfies `4 * s * R_T[a] ≤ T * K * S`. -/
theorem solveSaddleInt_regret_bound {P : SaddleParam} {S : ℤ} {s T : ℕ}
    (hP : SaddleValidParam P S)
    (hT_eq : T = 512 * (P.m + P.n) * s ^ 2)
    (hK_eq : P.K = 2 * ((P.m + P.n : ℕ) : ℤ) * (T : ℤ)) :
    let st := solveSaddleInt P T
    ∀ a < P.m + P.n, 4 * (s : ℤ) * st.R.getD a 0 ≤ (T : ℤ) * P.K * S :=
  fun _ ha => regret_bound_of_pot hP.hK hP.hS hT_eq (solveSaddleInt_inv hP hK_eq).hpot ha

end SaddleRegretMatching

end Papers.arxiv_2204_11525
