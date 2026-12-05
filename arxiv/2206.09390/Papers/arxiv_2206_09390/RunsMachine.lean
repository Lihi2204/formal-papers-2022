module

public import Papers.arxiv_2206_09390.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The $\mathrm{RUNS}(N, p, q)$ Hypothesis-Testing Machine and Absorption Probabilities

Formalization of the deterministic binary hypothesis-testing finite-state machine
$\mathrm{RUNS}(N, p, q)$ (`Definition`, `eq:start_state`, `Figure 2` / `fig:BHT_Machine`) and its
closed-form absorption probabilities (`eq:567`, `eq:572`) verified against the absorbing Markov
chain harmonic equations. Excursion occupation weights, expected holding-time identities, and
coupling monotonicity (`lem:monotone`) continue in `Papers.arxiv_2206_09390.RunsExcursion`.

## Main declarations

* `Papers.arxiv_2206_09390.runsStartRatio`, `runsStartReal`, `runsStartState`: optimal initial
  state $s = f(N, p, q) \in \{2, \ldots, N - 1\}$ (`eq:start_state`).
* `Papers.arxiv_2206_09390.RunsOutcome`, `runsTransition`, `runsAbsorbingUpdate`: deterministic
  transitions on the $N - 2$ internal states $\{2, \ldots, N - 1\}$ and $N$-state absorbing chain.
* `Papers.arxiv_2206_09390.runsExitLeftProb`, `runsExitRightProb`: closed-form left and right
  absorption probabilities $p_1(\theta)$ and $p_0(\theta)$ (`eq:567`, `eq:572`), verified against
  the absorbing Markov chain harmonic equations.

## Source correspondence

`estimation_colt.tex` (`arXiv:2206.09390v1`):
* Section 2 (`Definition`, `eq:start_state`, `Figure 2` / `fig:BHT_Machine`, lines 265–322):
  `runsStartRatio`, `runsStartState`, `RunsOutcome`, `runsTransition`, `runsAbsorbingUpdate`.
* Appendix A (`eq:567`, `eq:572`, `eq:optimal_s`, lines 565–585):
  `runsExitLeftProb`, `runsExitRightProb`, `runsAbsorbing_harmonic_left_eq`,
  `runsAbsorbing_harmonic_right_eq`.
-/

public section

open scoped BigOperators Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2206_09390

/-! ### 1. Optimal Initial State $f(N, p, q)$ (`eq:start_state`) -/

/-- Logarithmic weight ratio $\frac{\log(pq)}{\log(p(1-p)) + \log(q(1-q))}$ appearing in the
optimal initial state $s^*$ (`eq:start_state`, `eq:optimal_s`). -/
@[expose] noncomputable def runsStartRatio (p q : ℝ) : ℝ :=
  Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q)))

lemma runsStartRatio_def (p q : ℝ) :
    runsStartRatio p q = Real.log (p * q) / (Real.log (p * (1 - p)) + Real.log (q * (1 - q))) :=
  rfl

/-- Natural and base-2 logarithms yield the identical ratio `runsStartRatio p q`. -/
lemma runsStartRatio_eq_logb (p q : ℝ) :
    Real.logb 2 (p * q) / (Real.logb 2 (p * (1 - p)) + Real.logb 2 (q * (1 - q))) =
      runsStartRatio p q := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [Real.logb, Real.logb, Real.logb, runsStartRatio_def]
  field_simp [hlog2]

private lemma log_pq_denom_lt_log_pq {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < Real.log (p * q) := by
  have hp0 : 0 < p := hq.trans hqp
  have h1p : 0 < 1 - p := sub_pos.mpr hp
  have h1q : 0 < 1 - q := sub_pos.mpr (hqp.trans hp)
  have h1p_lt : 1 - p < 1 := sub_lt_self 1 hp0
  have h1q_lt : 1 - q < 1 := sub_lt_self 1 hq
  rw [← Real.log_mul (mul_pos hp0 h1p).ne' (mul_pos hq h1q).ne']
  refine Real.log_lt_log (mul_pos (mul_pos hp0 h1p) (mul_pos hq h1q)) ?_
  have hprod : (1 - p) * (1 - q) < 1 := by nlinarith
  calc p * (1 - p) * (q * (1 - q)) = (p * q) * ((1 - p) * (1 - q)) := by ring
    _ < (p * q) * 1 := mul_lt_mul_of_pos_left hprod (mul_pos hp0 hq)
    _ = p * q := mul_one _

private lemma log_pq_neg {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    Real.log (p * q) < 0 := by
  have hp0 : 0 < p := hq.trans hqp
  refine Real.log_neg (mul_pos hp0 hq) ?_
  nlinarith

/-- For $0 < q < p < 1$, `runsStartRatio p q` is strictly positive. -/
theorem runsStartRatio_pos {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    0 < runsStartRatio p q := by
  have hnum : Real.log (p * q) < 0 := log_pq_neg hq hqp hp
  have hden : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < 0 :=
    (log_pq_denom_lt_log_pq hq hqp hp).trans hnum
  rw [runsStartRatio_def]
  exact div_pos_of_neg_of_neg hnum hden

/-- For $0 < q < p < 1$, `runsStartRatio p q` is strictly less than $1$. -/
theorem runsStartRatio_lt_one {p q : ℝ} (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    runsStartRatio p q < 1 := by
  have hnum : Real.log (p * q) < 0 := log_pq_neg hq hqp hp
  have hlt : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < Real.log (p * q) :=
    log_pq_denom_lt_log_pq hq hqp hp
  have hden : Real.log (p * (1 - p)) + Real.log (q * (1 - q)) < 0 := hlt.trans hnum
  rw [runsStartRatio_def, div_lt_one_of_neg hden]
  exact hlt

/-- Continuous optimal starting position $s^* = 2 + \mathrm{runsStartRatio}(p, q)\cdot(N - 3)$
(`eq:optimal_s`). -/
@[expose] noncomputable def runsStartReal (N : ℕ) (p q : ℝ) : ℝ :=
  2 + runsStartRatio p q * ((N : ℝ) - 3)

lemma runsStartReal_def (N : ℕ) (p q : ℝ) :
    runsStartReal N p q = 2 + runsStartRatio p q * ((N : ℝ) - 3) :=
  rfl

/-- Rounded integer initial state $s = f(N, p, q) = 2 + \lceil s^* - 2 \rfloor$
(`eq:start_state`). -/
@[expose] noncomputable def runsStartState (N : ℕ) (p q : ℝ) : ℕ :=
  2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3)))

lemma runsStartState_def (N : ℕ) (p q : ℝ) :
    runsStartState N p q = 2 + Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) :=
  rfl

/-- The rounded initial state satisfies $2 \le f(N, p, q)$. -/
theorem runsStartState_ge_two {N : ℕ} {p q : ℝ} (_hN : 4 ≤ N) (_hq : 0 < q) (_hqp : q < p)
    (_hp : p < 1) :
    2 ≤ runsStartState N p q := by
  rw [runsStartState_def]; omega

/-- For $N \ge 4$ and $0 < q < p < 1$, the rounded initial state satisfies $f(N, p, q) \le N - 1$.
-/
theorem runsStartState_le_sub_one {N : ℕ} {p q : ℝ} (hN : 4 ≤ N) (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) :
    runsStartState N p q ≤ N - 1 := by
  have hr1 := runsStartRatio_lt_one hq hqp hp
  have hN3_pos : (0 : ℝ) < (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hy_lt : runsStartRatio p q * ((N : ℝ) - 3) < (N : ℝ) - 3 := by
    calc runsStartRatio p q * ((N : ℝ) - 3) < 1 * ((N : ℝ) - 3) :=
          mul_lt_mul_of_pos_right hr1 hN3_pos
      _ = (N : ℝ) - 3 := one_mul _
  have habs := abs_sub_round (runsStartRatio p q * ((N : ℝ) - 3))
  have hround_le_real :
      (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) < ((N - 3 : ℕ) : ℝ) + 1 := by
    have hcast : ((N - 3 : ℕ) : ℝ) = (N : ℝ) - 3 := Nat.cast_sub (by omega)
    have hle : (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) -
        runsStartRatio p q * ((N : ℝ) - 3) ≤ 1 / 2 := (abs_sub_le_iff.mp habs).2
    linarith
  have hround_le : round (runsStartRatio p q * ((N : ℝ) - 3)) ≤ (N - 3 : ℕ) := by
    have hlt_int : round (runsStartRatio p q * ((N : ℝ) - 3)) < ((N - 3 : ℕ) : ℤ) + 1 := by
      exact_mod_cast hround_le_real
    omega
  rw [runsStartState_def]; omega

/-- The integer initial state $f(N, p, q)$ lies within $1/2$ of the real optimum $s^*$. -/
theorem abs_runsStartState_sub_runsStartReal_le_half {N : ℕ} {p q : ℝ} (hN : 4 ≤ N) (hq : 0 < q)
    (hqp : q < p) (hp : p < 1) :
    |(runsStartState N p q : ℝ) - runsStartReal N p q| ≤ 1 / 2 := by
  have hr0 := runsStartRatio_pos hq hqp hp
  have hN3_pos : (0 : ℝ) < (N : ℝ) - 3 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hy_pos : 0 < runsStartRatio p q * ((N : ℝ) - 3) := mul_pos hr0 hN3_pos
  have habs := abs_sub_round (runsStartRatio p q * ((N : ℝ) - 3))
  have hround_nonneg : 0 ≤ round (runsStartRatio p q * ((N : ℝ) - 3)) := by
    have hge : runsStartRatio p q * ((N : ℝ) - 3) -
        (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) ≤ 1 / 2 := (abs_sub_le_iff.mp habs).1
    have hgt : (-1 : ℝ) < (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) := by linarith
    have hgt_int : (-1 : ℤ) < round (runsStartRatio p q * ((N : ℝ) - 3)) := by exact_mod_cast hgt
    omega
  have hcast_toNat :
      ((Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) : ℕ) : ℝ) =
        (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) := by
    have h1 : ((Int.toNat (round (runsStartRatio p q * ((N : ℝ) - 3))) : ℕ) : ℤ) =
        round (runsStartRatio p q * ((N : ℝ) - 3)) := Int.toNat_of_nonneg hround_nonneg
    exact_mod_cast h1
  have hdiff : (runsStartState N p q : ℝ) - runsStartReal N p q =
      (round (runsStartRatio p q * ((N : ℝ) - 3)) : ℝ) - runsStartRatio p q * ((N : ℝ) - 3) := by
    rw [runsStartState_def, runsStartReal_def]; push_cast; rw [hcast_toNat]; ring
  rw [hdiff, abs_sub_comm]; exact habs

/-! ### 2. The $\mathrm{RUNS}(N, s)$ Finite-State Machine (`Figure 2` / `fig:BHT_Machine`) -/

/-- Terminal decision outcome of a $\mathrm{RUNS}(N, s)$ mini-chain: exiting left decides
$\mathcal{H}_1$ (after a run of $s - 1$ zeros) and exiting right decides $\mathcal{H}_0$
(after a run of $N - s$ ones). -/
inductive RunsOutcome where
  | exitLeft
  | exitRight
  deriving DecidableEq, Repr

/-- Entry state index $s - 2 \in \mathrm{Fin}(N - 2)$ representing state
$s \in \{2, \ldots, N - 1\}$. -/
@[expose] def runsEntryIdx (N s : ℕ) (hN : 4 ≤ N) (hs : s ≤ N - 1) : Fin (N - 2) :=
  ⟨s - 2, by omega⟩

lemma runsEntryIdx_def (N s : ℕ) (hN : 4 ≤ N) (hs : s ≤ N - 1) :
    runsEntryIdx N s hN hs = ⟨s - 2, by omega⟩ :=
  rfl

@[simp]
lemma runsEntryIdx_val (N s : ℕ) (hN : 4 ≤ N) (hs : s ≤ N - 1) :
    (runsEntryIdx N s hN hs).val = s - 2 :=
  rfl

/-- Deterministic transition function of $\mathrm{RUNS}(N, s)$ on the $N - 2$ internal states
$\{2, \ldots, N - 1\}$ (indexed as `x : Fin (N - 2)` representing state $m = x.\mathrm{val} + 2$).
-/
@[expose] def runsTransition (N s : ℕ) (x : Fin (N - 2)) (bit : Bool) :
    Fin (N - 2) ⊕ RunsOutcome :=
  if bit then
    if s ≤ x.val + 2 then
      if h : x.val + 3 < N then
        .inl ⟨x.val + 1, by have hx := x.isLt; have := h; omega⟩
      else .inr .exitRight
    else
      if h : s + 1 < N then
        .inl ⟨s - 1, by have hx := x.isLt; have := h; omega⟩
      else .inr .exitRight
  else
    if h1 : x.val + 2 ≤ s then
      if h : 1 ≤ x.val then
        .inl ⟨x.val - 1, by have hx := x.isLt; have := h; omega⟩
      else .inr .exitLeft
    else
      if h : 3 ≤ s then
        .inl ⟨s - 3, by have hx := x.isLt; have hlt : s < x.val + 2 := Nat.not_le.mp h1; omega⟩
      else .inr .exitLeft

@[simp]
lemma runsTransition_true (N s : ℕ) (x : Fin (N - 2)) :
    runsTransition N s x true =
      if s ≤ x.val + 2 then
        if h : x.val + 3 < N then
          .inl ⟨x.val + 1, by have := x.isLt; have := h; omega⟩
        else .inr .exitRight
      else
        if h : s + 1 < N then
          .inl ⟨s - 1, by have := x.isLt; have := h; omega⟩
        else .inr .exitRight := by
  simp [runsTransition]

@[simp]
lemma runsTransition_false (N s : ℕ) (x : Fin (N - 2)) :
    runsTransition N s x false =
      if h1 : x.val + 2 ≤ s then
        if h : 1 ≤ x.val then
          .inl ⟨x.val - 1, by have := x.isLt; have := h; omega⟩
        else .inr .exitLeft
      else
        if h : 3 ≤ s then
          .inl ⟨s - 3, by have := x.isLt; have := Nat.not_le.mp h1; omega⟩
        else .inr .exitLeft := by
  simp [runsTransition]

/-- $N$-state absorbing transition rule for $\mathrm{RUNS}(N, s)$ on `Fin N`, where `0` represents
left-absorbing state $1$, `N - 1` represents right-absorbing state $N$, and `1 ≤ i.val ≤ N - 2`
represents internal state $m = i.\mathrm{val} + 1 \in \{2, \ldots, N - 1\}$. -/
@[expose] def runsAbsorbingUpdate (N s : ℕ) (i : Fin N) (bit : Bool) : Fin N :=
  if h0 : i.val = 0 then i
  else if h1 : i.val = N - 1 then i
  else
    match runsTransition N s ⟨i.val - 1, by have hi := i.isLt; omega⟩ bit with
    | .inl y => ⟨y.val + 1, by have hi := i.isLt; have hy := y.isLt; omega⟩
    | .inr .exitLeft => ⟨0, by have hi := i.isLt; omega⟩
    | .inr .exitRight => ⟨N - 1, by have hi := i.isLt; omega⟩

@[simp]
lemma runsAbsorbingUpdate_zero (N s : ℕ) (h0 : 0 < N) (bit : Bool) :
    runsAbsorbingUpdate N s ⟨0, h0⟩ bit = ⟨0, h0⟩ := by
  simp [runsAbsorbingUpdate]

@[simp]
lemma runsAbsorbingUpdate_last (N s : ℕ) (hN : 4 ≤ N) (bit : Bool) :
    runsAbsorbingUpdate N s ⟨N - 1, by omega⟩ bit = ⟨N - 1, by omega⟩ := by
  have hne : N - 1 ≠ 0 := by omega
  simp [runsAbsorbingUpdate, hne]

private lemma runsAbsorbingUpdate_internal_true {N s : ℕ} (hN : 4 ≤ N) (hs2 : s ≤ N - 1)
    {i : Fin N} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ N - 2) :
    (runsAbsorbingUpdate N s i true).val =
      if s ≤ i.val + 1 then i.val + 1 else s := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ N - 1 := by omega
  simp only [runsAbsorbingUpdate, h0, ↓reduceDIte, h1, runsTransition_true]
  split_ifs <;> simp <;> omega

private lemma runsAbsorbingUpdate_internal_false {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    {i : Fin N} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ N - 2) :
    (runsAbsorbingUpdate N s i false).val =
      if i.val + 1 ≤ s then i.val - 1 else s - 2 := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ N - 1 := by omega
  simp only [runsAbsorbingUpdate, h0, ↓reduceDIte, h1, runsTransition_false]
  split_ifs <;> simp <;> omega

/-- Transition matrix $P_{\mathrm{abs}}(\theta)$ of the $N$-state absorbing $\mathrm{RUNS}(N, s)$
Markov chain on `Fin N`. -/
@[expose] noncomputable def runsAbsorbingMatrix (N s : ℕ) (θ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  transitionMatrix (runsAbsorbingUpdate N s) θ

lemma runsAbsorbingMatrix_apply (N s : ℕ) (θ : ℝ) (i j : Fin N) :
    runsAbsorbingMatrix N s θ i j =
      (if runsAbsorbingUpdate N s i false = j then 1 - θ else 0) +
        (if runsAbsorbingUpdate N s i true = j then θ else 0) :=
  rfl

/-- Sub-stochastic transition matrix $P_{\mathrm{int}}(\theta)$ on the $N - 2$ transient internal
states `Fin (N - 2)`. -/
@[expose] noncomputable def runsInternalMatrix (N s : ℕ) (θ : ℝ) :
    Matrix (Fin (N - 2)) (Fin (N - 2)) ℝ :=
  Matrix.of fun x y ↦
    (if runsTransition N s x false = .inl y then 1 - θ else 0) +
      (if runsTransition N s x true = .inl y then θ else 0)

lemma runsInternalMatrix_apply (N s : ℕ) (θ : ℝ) (x y : Fin (N - 2)) :
    runsInternalMatrix N s θ x y =
      (if runsTransition N s x false = .inl y then 1 - θ else 0) +
        (if runsTransition N s x true = .inl y then θ else 0) :=
  rfl

private lemma pow_runsAbsorbingMatrix_pos_of_orbit {N s : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (i : Fin N) (bits : List Bool) :
    0 < ((runsAbsorbingMatrix N s θ ^ bits.length) i
      (bits.foldl (runsAbsorbingUpdate N s) i)) := by
  induction bits generalizing i with
  | nil => simp [pow_zero]
  | cons b bs ih =>
    simp only [List.length_cons, List.foldl_cons, pow_succ', Matrix.mul_apply]
    set j := runsAbsorbingUpdate N s i b
    have hstep : 0 < runsAbsorbingMatrix N s θ i j := by
      cases b
      · have h1 : 0 < 1 - θ := sub_pos.mpr hθ1
        have h2 : 0 ≤ (if runsAbsorbingUpdate N s i true = j then θ else 0) := by
          split_ifs <;> linarith
        simp only [runsAbsorbingMatrix_apply, j, ↓reduceIte]; linarith
      · have h1 : 0 ≤ (if runsAbsorbingUpdate N s i false = j then 1 - θ else 0) := by
          split_ifs <;> linarith
        simp only [runsAbsorbingMatrix_apply, j, ↓reduceIte]; linarith
    have hnonneg := isStochasticMatrix_transitionMatrix (runsAbsorbingUpdate N s) ⟨hθ0.le, hθ1.le⟩
    refine Finset.sum_pos' (fun m _ ↦ mul_nonneg (hnonneg.1 i m) ?_)
      ⟨j, Finset.mem_univ j, mul_pos hstep (ih j)⟩
    have hpow :
        IsStochasticMatrix (transitionMatrix (runsAbsorbingUpdate N s) θ ^ bs.length) := by
      clear hstep ih
      induction bs.length with
      | zero =>
        exact ⟨fun a c ↦ by simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num,
          fun a ↦ by simp [pow_zero, Matrix.one_apply]⟩
      | succ n ihn =>
        rw [pow_succ]
        refine ⟨fun a c ↦ ?_, fun a ↦ ?_⟩
        · rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ihn.1 a r) (hnonneg.1 r c)
        · simp_rw [Matrix.mul_apply]; rw [Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hnonneg.2, mul_one]; exact ihn.2 a
    exact hpow.1 m _

private lemma foldl_true_eq_last {N s : ℕ} (hN : 4 ≤ N) (hs2 : s ≤ N - 1)
    {i : Fin N} (hi1 : 1 ≤ i.val) :
    ((List.replicate N true).foldl (runsAbsorbingUpdate N s) i).val = N - 1 := by
  have hstep : ∀ k (j : Fin N), 1 ≤ j.val →
      min (N - 1) (j.val + k) ≤
        ((List.replicate k true).foldl (runsAbsorbingUpdate N s) j).val := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj1
      simp only [List.replicate_succ, List.foldl_cons]
      set j' := runsAbsorbingUpdate N s j true
      have hj' : min (N - 1) (j.val + 1) ≤ j'.val := by
        by_cases hj2 : j.val = N - 1
        · have heq : j = ⟨N - 1, by omega⟩ := Fin.ext hj2
          simp [j', heq, runsAbsorbingUpdate_last N s hN]
        · have hjle : j.val ≤ N - 2 := by omega
          have hval := runsAbsorbingUpdate_internal_true hN hs2 hj1 hjle
          dsimp [j']; rw [hval]; split_ifs <;> omega
      have hrec := ih j' (by omega); omega
  have hN1 := hstep N i hi1
  have hlt : ((List.replicate N true).foldl (runsAbsorbingUpdate N s) i).val < N :=
    ((List.replicate N true).foldl (runsAbsorbingUpdate N s) i).isLt
  omega

private lemma foldl_false_eq_zero {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    {i : Fin N} (hi2 : i.val ≤ N - 2) :
    ((List.replicate N false).foldl (runsAbsorbingUpdate N s) i).val = 0 := by
  have hstep : ∀ k (j : Fin N), j.val ≤ N - 2 →
      ((List.replicate k false).foldl (runsAbsorbingUpdate N s) j).val ≤ j.val - k := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj2
      simp only [List.replicate_succ, List.foldl_cons]
      set j' := runsAbsorbingUpdate N s j false
      have hj' : j'.val ≤ j.val - 1 := by
        by_cases hj0 : j.val = 0
        · have heq : j = ⟨0, by omega⟩ := Fin.ext hj0
          simp [j', heq, runsAbsorbingUpdate_zero]
        · have hjge : 1 ≤ j.val := by omega
          have hval := runsAbsorbingUpdate_internal_false hN hs1 hjge hj2
          dsimp [j']; rw [hval]; split_ifs <;> omega
      have hrec := ih j' (by omega); omega
  have hN0 := hstep N i hi2; omega

/-- From every internal state $i \in \{1, \ldots, N - 2\}$ and for every $\theta \in (0, 1)$, both
absorbing states $0$ and $N - 1$ are reachable in $N$ steps. -/
theorem runsAbsorbingMatrix_reaches_both {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {i : Fin N} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ N - 2) :
    0 < (runsAbsorbingMatrix N s θ ^ N) i ⟨0, by omega⟩ ∧
      0 < (runsAbsorbingMatrix N s θ ^ N) i ⟨N - 1, by omega⟩ := by
  refine ⟨?_, ?_⟩
  · have hpos := pow_runsAbsorbingMatrix_pos_of_orbit (N := N) (s := s) hθ0 hθ1 i
      (List.replicate N false)
    have hlen : (List.replicate N false).length = N := List.length_replicate
    have hend : (List.replicate N false).foldl (runsAbsorbingUpdate N s) i = ⟨0, by omega⟩ :=
      Fin.ext (foldl_false_eq_zero hN hs1 hi2)
    rw [hlen, hend] at hpos
    exact hpos
  · have hpos := pow_runsAbsorbingMatrix_pos_of_orbit (N := N) (s := s) hθ0 hθ1 i
      (List.replicate N true)
    have hlen : (List.replicate N true).length = N := List.length_replicate
    have hend : (List.replicate N true).foldl (runsAbsorbingUpdate N s) i = ⟨N - 1, by omega⟩ :=
      Fin.ext (foldl_true_eq_last hN hs2 hi1)
    rw [hlen, hend] at hpos
    exact hpos

/-! ### 3. Closed-Form Absorption Probabilities and Harmonic Verification (`eq:567`, `eq:572`) -/

/-- Closed-form probability $p_1(\theta)$ that $\mathrm{RUNS}(N, s)$ decides $\mathcal{H}_1$
(exits left at state $1$) under $\mathrm{Bern}(\theta)$ (`eq:567`). -/
@[expose] noncomputable def runsExitLeftProb (N s : ℕ) (θ : ℝ) : ℝ :=
  (1 - θ ^ (N - s)) / (1 + θ ^ (N - s - 1) / (1 - θ) ^ (s - 2) - θ ^ (N - s - 1))

lemma runsExitLeftProb_def (N s : ℕ) (θ : ℝ) :
    runsExitLeftProb N s θ =
      (1 - θ ^ (N - s)) / (1 + θ ^ (N - s - 1) / (1 - θ) ^ (s - 2) - θ ^ (N - s - 1)) :=
  rfl

/-- Closed-form probability $p_0(\theta)$ that $\mathrm{RUNS}(N, s)$ decides $\mathcal{H}_0$
(exits right at state $N$) under $\mathrm{Bern}(\theta)$ (`eq:572`). -/
@[expose] noncomputable def runsExitRightProb (N s : ℕ) (θ : ℝ) : ℝ :=
  (1 - (1 - θ) ^ (s - 1)) / (1 + (1 - θ) ^ (s - 2) / θ ^ (N - s - 1) - (1 - θ) ^ (s - 2))

lemma runsExitRightProb_def (N s : ℕ) (θ : ℝ) :
    runsExitRightProb N s θ =
      (1 - (1 - θ) ^ (s - 1)) / (1 + (1 - θ) ^ (s - 2) / θ ^ (N - s - 1) - (1 - θ) ^ (s - 2)) :=
  rfl

lemma pow_sub_one_mul {x : ℝ} {n : ℕ} (hn : 1 ≤ n) : x ^ n = x * x ^ (n - 1) := by
  have heq : n = (n - 1) + 1 := by omega
  nth_rw 1 [heq]; rw [pow_succ']

lemma pow_sub_one_mul_right {x : ℝ} {n : ℕ} (hn : 1 ≤ n) : x ^ n = x ^ (n - 1) * x := by
  have heq : n = (n - 1) + 1 := by omega
  nth_rw 1 [heq]; rw [pow_succ]

lemma runs_common_denom_pos (N s : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  set A := θ ^ (N - s - 1)
  set B := (1 - θ) ^ (s - 2)
  have hA0 : 0 < A := pow_pos hθ0 _
  have hB0 : 0 < B := pow_pos h1θ _
  have hA1 : A ≤ 1 := pow_le_one₀ hθ0.le hθ1.le
  have hB1 : B ≤ 1 := pow_le_one₀ h1θ.le (by linarith)
  have hid : A + B - A * B = 1 - (1 - A) * (1 - B) := by ring
  rw [hid]
  have h1A : 1 - A < 1 := sub_lt_self 1 hA0
  have h1B : 1 - B < 1 := sub_lt_self 1 hB0
  have h1A0 : 0 ≤ 1 - A := sub_nonneg.mpr hA1
  have h1B0 : 0 ≤ 1 - B := sub_nonneg.mpr hB1
  nlinarith

lemma runsExitLeftProb_eq_rational (N s : ℕ) {θ : ℝ} (_hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExitLeftProb N s θ =
      ((1 - θ) ^ (s - 2) * (1 - θ ^ (N - s))) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) := by
  have hB : (1 - θ) ^ (s - 2) ≠ 0 := (pow_pos (sub_pos.mpr hθ1) _).ne'
  rw [runsExitLeftProb_def]; field_simp [hB]; ring

lemma runsExitRightProb_eq_rational (N s : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (_hθ1 : θ < 1) :
    runsExitRightProb N s θ =
      (θ ^ (N - s - 1) * (1 - (1 - θ) ^ (s - 1))) /
        (θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2)) := by
  have hA : θ ^ (N - s - 1) ≠ 0 := (pow_pos hθ0 _).ne'
  rw [runsExitRightProb_def]; field_simp [hA]

/-- For $\theta \in (0, 1)$, $p_1(\theta) > 0$. -/
theorem runsExitLeftProb_pos {N s : ℕ} (_hN : 4 ≤ N) (_hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < runsExitLeftProb N s θ := by
  rw [runsExitLeftProb_eq_rational N s hθ0 hθ1]
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hθ1) _)
    (sub_pos.mpr (pow_lt_one₀ hθ0.le hθ1 (by omega)))) (runs_common_denom_pos N s hθ0 hθ1)

/-- For $\theta \in (0, 1)$, $p_0(\theta) > 0$. -/
theorem runsExitRightProb_pos {N s : ℕ} (_hN : 4 ≤ N) (hs1 : 2 ≤ s) (_hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < runsExitRightProb N s θ := by
  rw [runsExitRightProb_eq_rational N s hθ0 hθ1]
  exact div_pos (mul_pos (pow_pos hθ0 _)
    (sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr hθ1).le (by linarith) (by omega))))
    (runs_common_denom_pos N s hθ0 hθ1)

/-- The left and right exit probabilities sum to $1$: $p_1(\theta) + p_0(\theta) = 1$. -/
theorem runsExitLeftProb_add_runsExitRightProb {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s)
    (hs2 : s ≤ N - 1) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExitLeftProb N s θ + runsExitRightProb N s θ = 1 := by
  rw [runsExitLeftProb_eq_rational N s hθ0 hθ1, runsExitRightProb_eq_rational N s hθ0 hθ1,
    ← add_div]
  have hC : θ ^ (N - s - 1) + (1 - θ) ^ (s - 2) - θ ^ (N - s - 1) * (1 - θ) ^ (s - 2) ≠ 0 :=
    (runs_common_denom_pos N s hθ0 hθ1).ne'
  have hs_sub : s - 1 - 1 = s - 2 := by omega
  rw [div_eq_one_iff_eq hC, pow_sub_one_mul (show 1 ≤ N - s by omega),
    pow_sub_one_mul (show 1 ≤ s - 1 by omega), hs_sub]; ring

theorem runsExitLeftProb_lt_one {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExitLeftProb N s θ < 1 := by
  linarith [runsExitRightProb_pos hN hs1 hs2 hθ0 hθ1,
    runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ0 hθ1]

theorem runsExitRightProb_lt_one {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    runsExitRightProb N s θ < 1 := by
  linarith [runsExitLeftProb_pos hN hs1 hs2 hθ0 hθ1,
    runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ0 hθ1]

private lemma sum_runsAbsorbingMatrix_mul {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    (θ : ℝ) (h : Fin N → ℝ) {i : Fin N} (hi1 : 1 ≤ i.val) (hi2 : i.val ≤ N - 2) :
    ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j =
      (1 - θ) * h ⟨if i.val + 1 ≤ s then i.val - 1 else s - 2, by split_ifs <;> omega⟩ +
        θ * h ⟨if s ≤ i.val + 1 then i.val + 1 else s, by split_ifs <;> omega⟩ := by
  simp only [runsAbsorbingMatrix_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hL : runsAbsorbingUpdate N s i false =
      ⟨if i.val + 1 ≤ s then i.val - 1 else s - 2, by split_ifs <;> omega⟩ :=
    Fin.ext (runsAbsorbingUpdate_internal_false hN hs1 hi1 hi2)
  have hR : runsAbsorbingUpdate N s i true =
      ⟨if s ≤ i.val + 1 then i.val + 1 else s, by split_ifs <;> omega⟩ :=
    Fin.ext (runsAbsorbingUpdate_internal_true hN hs2 hi1 hi2)
  rw [hL, hR]

/-- Uniqueness of the absorbing harmonic function for left exit (`eq:567`): any harmonic vector
$h_L : \mathrm{Fin}\, N \to \mathbb{R}$ for $P_{\mathrm{abs}}(\theta)$ with $h_L(0) = 1$ and
$h_L(N - 1) = 0$ satisfies $h_L(s - 1) = \mathrm{runsExitLeftProb}\, N\, s\, \theta$. -/
theorem runsAbsorbing_harmonic_left_eq {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : Fin N → ℝ)
    (h0 : h ⟨0, by omega⟩ = 1) (h1 : h ⟨N - 1, by omega⟩ = 0)
    (hharm : ∀ i : Fin N, 1 ≤ i.val → i.val ≤ N - 2 →
      h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j) :
    h ⟨s - 1, by omega⟩ = runsExitLeftProb N s θ := by
  have hsN : s < N := by omega
  have hright : ∀ r : ℕ, (hr : r ≤ N - s) →
      h ⟨N - 1 - r, by omega⟩ = (1 - θ ^ r) * h ⟨s - 2, by omega⟩ := by
    intro r
    induction r with
    | zero => intro _; simp [h1]
    | succ r ih =>
      intro hr
      set idx : Fin N := ⟨N - 1 - (r + 1), by omega⟩
      have hi1 : 1 ≤ idx.val := by simp only [idx]; have := hr; have := hs2; omega
      have hi2 : idx.val ≤ N - 2 := by simp only [idx]; have := hr; have := hs2; omega
      have heq := hharm idx hi1 hi2
      rw [sum_runsAbsorbingMatrix_mul hN hs1 hs2 θ h hi1 hi2] at heq
      have hfin1 : (⟨if idx.val + 1 ≤ s then idx.val - 1 else s - 2, by
          split_ifs <;> omega⟩ : Fin N) = ⟨s - 2, by omega⟩ := by
        ext; simp only [idx]; have := hr; have := hs2; split_ifs <;> omega
      have hfin2 : (⟨if s ≤ idx.val + 1 then idx.val + 1 else s, by
          split_ifs <;> omega⟩ : Fin N) = ⟨N - 1 - r, by omega⟩ := by
        ext; simp only [idx]; have := hr; have := hs2; split_ifs <;> omega
      rw [hfin1, hfin2, ih (by omega)] at heq
      calc h ⟨N - 1 - (r + 1), by omega⟩ = h idx := rfl
        _ = (1 - θ) * h ⟨s - 2, by omega⟩ + θ * ((1 - θ ^ r) * h ⟨s - 2, by omega⟩) := heq
        _ = (1 - θ ^ (r + 1)) * h ⟨s - 2, by omega⟩ := by rw [pow_succ']; ring
  have hleft : ∀ r : ℕ, (hr : r ≤ s - 1) →
      h ⟨r, by omega⟩ = (1 - (1 - θ) ^ r) * h ⟨s, by omega⟩ + (1 - θ) ^ r := by
    intro r
    induction r with
    | zero => intro _; simp [h0]
    | succ r ih =>
      intro hr
      set idx : Fin N := ⟨r + 1, by omega⟩
      have hi1 : 1 ≤ idx.val := by simp only [idx]; have := hr; have := hs2; omega
      have hi2 : idx.val ≤ N - 2 := by simp only [idx]; have := hr; have := hs2; omega
      have heq := hharm idx hi1 hi2
      rw [sum_runsAbsorbingMatrix_mul hN hs1 hs2 θ h hi1 hi2] at heq
      have hfin1 : (⟨if idx.val + 1 ≤ s then idx.val - 1 else s - 2, by
          split_ifs <;> omega⟩ : Fin N) = ⟨r, by omega⟩ := by
        ext; simp only [idx]; have := hr; have := hs1; split_ifs <;> omega
      have hfin2 : (⟨if s ≤ idx.val + 1 then idx.val + 1 else s, by
          split_ifs <;> omega⟩ : Fin N) = ⟨s, by omega⟩ := by
        ext; simp only [idx]; have := hr; have := hs1; split_ifs <;> omega
      rw [hfin1, hfin2, ih (by omega)] at heq
      calc h ⟨r + 1, by omega⟩ = h idx := rfl
        _ = (1 - θ) * ((1 - (1 - θ) ^ r) * h ⟨s, by omega⟩ + (1 - θ) ^ r) +
              θ * h ⟨s, by omega⟩ := heq
        _ = (1 - (1 - θ) ^ (r + 1)) * h ⟨s, by omega⟩ + (1 - θ) ^ (r + 1) := by
            rw [pow_succ']; ring
  have hs_idx : (⟨s, by omega⟩ : Fin N) = ⟨N - 1 - (N - s - 1), by omega⟩ := by ext; simp; omega
  have hs1_idx : (⟨s - 1, by omega⟩ : Fin N) = ⟨N - 1 - (N - s), by omega⟩ := by ext; simp; omega
  have h_s : h ⟨s, by omega⟩ = (1 - θ ^ (N - s - 1)) * h ⟨s - 2, by omega⟩ := by
    rw [hs_idx]; exact hright (N - s - 1) (by omega)
  have h_s2 : h ⟨s - 2, by omega⟩ = (1 - (1 - θ) ^ (s - 2)) * h ⟨s, by omega⟩ +
      (1 - θ) ^ (s - 2) := hleft (s - 2) (by omega)
  have h_s1 : h ⟨s - 1, by omega⟩ = (1 - θ ^ (N - s)) * h ⟨s - 2, by omega⟩ := by
    rw [hs1_idx]; exact hright (N - s) le_rfl
  set A := θ ^ (N - s - 1)
  set B := (1 - θ) ^ (s - 2)
  set C := A + B - A * B
  have hC_pos : 0 < C := runs_common_denom_pos N s hθ0 hθ1
  have hlin : h ⟨s - 2, by omega⟩ * C = B := by
    calc h ⟨s - 2, by omega⟩ * C
        = h ⟨s - 2, by omega⟩ - (1 - B) * ((1 - A) * h ⟨s - 2, by omega⟩) := by dsimp [C]; ring
      _ = h ⟨s - 2, by omega⟩ - (1 - B) * h ⟨s, by omega⟩ := by rw [← h_s]
      _ = B := by linarith [h_s2]
  have hs2_val : h ⟨s - 2, by omega⟩ = B / C := (eq_div_iff hC_pos.ne').mpr hlin
  rw [h_s1, hs2_val, runsExitLeftProb_eq_rational N s hθ0 hθ1]; dsimp [B, C, A]; ring

/-- Existence of the left-absorption probability vector $h_L$ satisfying the boundary conditions
and harmonic equations of $P_{\mathrm{abs}}(\theta)$. -/
theorem exists_runsAbsorbing_harmonic_left {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ h : Fin N → ℝ,
      h ⟨0, by omega⟩ = 1 ∧ h ⟨N - 1, by omega⟩ = 0 ∧
      (∀ i : Fin N, 1 ≤ i.val → i.val ≤ N - 2 →
        h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j) ∧
      h ⟨s - 1, by omega⟩ = runsExitLeftProb N s θ := by
  have hsN : s < N := by omega
  set A := θ ^ (N - s - 1)
  set B := (1 - θ) ^ (s - 2)
  set C := A + B - A * B
  have hC_ne : C ≠ 0 := (runs_common_denom_pos N s hθ0 hθ1).ne'
  let vL : ℝ := B / C
  let vR : ℝ := (1 - A) * B / C
  let h : Fin N → ℝ := fun i ↦
    if i.val ≤ s - 2 then (1 - (1 - θ) ^ i.val) * vR + (1 - θ) ^ i.val
    else (1 - θ ^ (N - 1 - i.val)) * vL
  have hh0 : h ⟨0, by omega⟩ = 1 := by simp [h]
  have hh1 : h ⟨N - 1, by omega⟩ = 0 := by
    have hgt : ¬ N - 1 ≤ s - 2 := by omega
    simp [h, hgt]
  have hhs2 : h ⟨s - 2, by omega⟩ = vL := by
    simp only [h, le_rfl, ↓reduceIte]; dsimp [vR, vL]
    rw [mul_div_assoc', div_add' _ _ _ hC_ne]; congr 1; dsimp [C]; ring
  have hhs : h ⟨s, by omega⟩ = vR := by
    have hgt : ¬ s ≤ s - 2 := by omega
    simp only [h, hgt, ↓reduceIte]
    have hexp : N - 1 - s = N - s - 1 := by have := hs2; omega
    rw [hexp]; dsimp [vR, vL, A]; ring
  have hharm : ∀ i : Fin N, 1 ≤ i.val → i.val ≤ N - 2 →
      h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j := by
    intro i hi1 hi2
    rw [sum_runsAbsorbingMatrix_mul hN hs1 hs2 θ h hi1 hi2]
    by_cases hi_le : i.val ≤ s - 2
    · have hcond2 : ¬ s ≤ i.val + 1 := by have := hi_le; have := hs1; omega
      have him1_le : i.val - 1 ≤ s - 2 := by have := hi_le; omega
      have hfin1 : (⟨if i.val + 1 ≤ s then i.val - 1 else s - 2, by
          split_ifs <;> omega⟩ : Fin N) = ⟨i.val - 1, by omega⟩ := by
        ext; dsimp only
        exact ite_eq_left_iff.mpr fun hn ↦ absurd (by have := hi_le; have := hs1; omega) hn
      have hfin2 : (⟨if s ≤ i.val + 1 then i.val + 1 else s,
          by simp only [hcond2, ↓reduceIte]; exact hsN⟩ : Fin N) = ⟨s, hsN⟩ := by
        ext; simp only [hcond2, ↓reduceIte]
      rw [hfin1, hfin2, hhs]; simp only [h, hi_le, him1_le, ↓reduceIte]
      rw [pow_sub_one_mul hi1]; ring
    · have his_gt : s ≤ i.val + 1 := by have := hi_le; have := hs1; omega
      have hip1_gt : ¬ i.val + 1 ≤ s - 2 := by have := hi_le; have := hs1; omega
      have hfin1 : (⟨if i.val + 1 ≤ s then i.val - 1 else s - 2, by
          have := hs2; have := hN; split_ifs <;> omega⟩ : Fin N) =
          ⟨s - 2, by have := hs2; have := hN; omega⟩ := by
        ext; dsimp only; split_ifs <;> (have := hi_le; have := hs1; omega)
      have hfin2 : (⟨if s ≤ i.val + 1 then i.val + 1 else s,
          by simp only [his_gt, ↓reduceIte]; omega⟩ : Fin N) = ⟨i.val + 1, by omega⟩ := by
        ext; simp only [his_gt, ↓reduceIte]
      rw [hfin1, hfin2, hhs2]
      simp only [h, hi_le, hip1_gt, ↓reduceIte]
      have hexp : θ ^ (N - 1 - i.val) = θ * θ ^ (N - 1 - (i.val + 1)) := by
        have heq : N - 1 - i.val = (N - 1 - (i.val + 1)) + 1 := by omega
        nth_rw 1 [heq]; rw [pow_succ']
      rw [hexp]; ring
  exact ⟨h, hh0, hh1, hharm, runsAbsorbing_harmonic_left_eq hN hs1 hs2 hθ0 hθ1 h hh0 hh1 hharm⟩

private lemma runsAbsorbingMatrix_harm_sub_one {N s : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {h : Fin N → ℝ} {i : Fin N} (hi : h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j) :
    1 - h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * (1 - h j) := by
  have hrow : ∑ j : Fin N, runsAbsorbingMatrix N s θ i j = 1 :=
    (isStochasticMatrix_transitionMatrix (runsAbsorbingUpdate N s) ⟨hθ0.le, hθ1.le⟩).2 i
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [hrow, ← hi]

/-- Uniqueness of the absorbing harmonic function for right exit (`eq:572`): any harmonic vector
$h_R : \mathrm{Fin}\, N \to \mathbb{R}$ for $P_{\mathrm{abs}}(\theta)$ with $h_R(0) = 0$ and
$h_R(N - 1) = 1$ satisfies $h_R(s - 1) = \mathrm{runsExitRightProb}\, N\, s\, \theta$. -/
theorem runsAbsorbing_harmonic_right_eq {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (h : Fin N → ℝ)
    (h0 : h ⟨0, by omega⟩ = 0) (h1 : h ⟨N - 1, by omega⟩ = 1)
    (hharm : ∀ i : Fin N, 1 ≤ i.val → i.val ≤ N - 2 →
      h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j) :
    h ⟨s - 1, by omega⟩ = runsExitRightProb N s θ := by
  have hcomp_eq := runsAbsorbing_harmonic_left_eq hN hs1 hs2 hθ0 hθ1 (fun i ↦ 1 - h i)
    (by simp [h0]) (by simp [h1])
    (fun i hi1 hi2 ↦ runsAbsorbingMatrix_harm_sub_one hθ0 hθ1 (hharm i hi1 hi2))
  have hsum := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ0 hθ1; linarith

/-- Existence of the right-absorption probability vector $h_R$ satisfying the boundary conditions
and harmonic equations of $P_{\mathrm{abs}}(\theta)$. -/
theorem exists_runsAbsorbing_harmonic_right {N s : ℕ} (hN : 4 ≤ N) (hs1 : 2 ≤ s) (hs2 : s ≤ N - 1)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ h : Fin N → ℝ,
      h ⟨0, by omega⟩ = 0 ∧ h ⟨N - 1, by omega⟩ = 1 ∧
      (∀ i : Fin N, 1 ≤ i.val → i.val ≤ N - 2 →
        h i = ∑ j : Fin N, runsAbsorbingMatrix N s θ i j * h j) ∧
      h ⟨s - 1, by omega⟩ = runsExitRightProb N s θ := by
  obtain ⟨hL, hL0, hL1, hLharm, _⟩ := exists_runsAbsorbing_harmonic_left hN hs1 hs2 hθ0 hθ1
  refine ⟨fun i ↦ 1 - hL i, by simp [hL0], by simp [hL1],
    fun i hi1 hi2 ↦ runsAbsorbingMatrix_harm_sub_one hθ0 hθ1 (hLharm i hi1 hi2), ?_⟩
  have hsum := runsExitLeftProb_add_runsExitRightProb hN hs1 hs2 hθ0 hθ1; linarith

end Papers.arxiv_2206_09390
