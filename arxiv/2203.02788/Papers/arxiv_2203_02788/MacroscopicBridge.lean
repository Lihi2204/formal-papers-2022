module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.MacroscopicIdentities
public import Papers.arxiv_2203_02788.NewtonianFeedback
public import Papers.arxiv_2203_02788.RelativisticFeedback

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic $O(n^{-p})$ Notation, 2D-to-1D Embedding, and Continuity Limit (`arXiv:2203.02788`)

Formalizes the Section 1 asymptotic $O(n^{-p})$ notation, the collinear embedding of 1D
longitudinal solutions under Assumption H into the 2D closed-loop PRCC and NCC bicycle models,
iterated integral remainder bounds, and the $n \to \infty$ passage to the macroscopic continuity
equation `SatisfiesContinuityPDE` under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `IsBigOInvPow`, `EqAddBigOInvPow`, `tendsto_zero_of_isBigOInvPow`, `isBigOInvPow_of_le`,
  `isBigOInvPow_mul_bounded`, `isBigOInvPow_add`, `eqAddBigOInvPow_trans`: $O(n^{-p})$ notation.
* `lineState`, `lineState_mem_roadDomain_iff`, `isBicycleTrajectoryOn_line_prcc_iff`,
  `isBicycleTrajectoryOn_line_ncc_iff`: 2D-to-1D closed-loop equivalence under Assumption H.
* `bound_double_integral`, `bound_triple_integral`, `interp_continuity_residual_bound`,
  `tendsto_continuityPDE_of_interp`: continuity equation $O(n^{-1})$ residual and $n \to \infty$
  limit (`\eqref{A.10}` to `\eqref{GrindEQ__4_3_}`).

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022):
* Section 1 Notation (line 86), Section 4 Assumption H, Appendix `\eqref{A.1}`–`\eqref{A.5}`,
  `\eqref{A.10}`, `\eqref{A.23}`–`\eqref{A.27}`. Source discrepancies: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### 1. Asymptotic $O(n^{-p})$ Notation and Closure Lemmas -/

section BigONotation

/-- Asymptotic bound `a(n) = O(n^{-p})` from Section 1 (`Notation`, line 86): there exists
`K > 0` independent of `n ≥ 1` such that `|a n| ≤ K * (n : ℝ) ^ (-p)` for all `n ≥ 1`. -/
def IsBigOInvPow (p : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ K > 0, ∀ n : ℕ, 1 ≤ n → |a n| ≤ K * (n : ℝ) ^ (-p)

lemma isBigOInvPow_def (p : ℝ) (a : ℕ → ℝ) :
    IsBigOInvPow p a ↔ ∃ K > 0, ∀ n : ℕ, 1 ≤ n → |a n| ≤ K * (n : ℝ) ^ (-p) := by rfl

/-- Asymptotic equality `a(n) = b(n) + O(n^{-p})` (`Notation`, line 86). -/
def EqAddBigOInvPow (p : ℝ) (a b : ℕ → ℝ) : Prop :=
  IsBigOInvPow p (fun n ↦ a n - b n)

lemma eqAddBigOInvPow_def (p : ℝ) (a b : ℕ → ℝ) :
    EqAddBigOInvPow p a b ↔ IsBigOInvPow p (fun n ↦ a n - b n) := by rfl

@[simp, grind =] theorem eqAddBigOInvPow_iff (p : ℝ) (a b : ℕ → ℝ) :
    EqAddBigOInvPow p a b ↔ ∃ K > 0, ∀ n : ℕ, 1 ≤ n → |a n - b n| ≤ K * (n : ℝ) ^ (-p) := by rfl

/-- Any sequence `a(n) = O(n^{-p})` with `0 < p` converges to `0` as `n → ∞`. -/
theorem tendsto_zero_of_isBigOInvPow {p : ℝ} (hp : 0 < p) {a : ℕ → ℝ} (ha : IsBigOInvPow p a) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨K, hK, hbd⟩ := ha
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ ↦ K * (n : ℝ) ^ (-p)) atTop (𝓝 0) := by
    simpa using hpow.const_mul K
  have hneg : Tendsto (fun n : ℕ ↦ -(K * (n : ℝ) ^ (-p))) atTop (𝓝 0) := by
    simpa using hmul.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hmul
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn)).1⟩)
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (abs_le.mp (hbd n hn)).2⟩)

/-- Monotonicity in the decay exponent: `p ≤ q` implies `O(n^{-q}) ⊆ O(n^{-p})`. -/
theorem isBigOInvPow_of_le {p q : ℝ} (hpq : p ≤ q) {a : ℕ → ℝ} (ha : IsBigOInvPow q a) :
    IsBigOInvPow p a := by
  obtain ⟨K, hK, hbd⟩ := ha
  refine ⟨K, hK, fun n hn ↦ (hbd n hn).trans (mul_le_mul_of_nonneg_left ?_ hK.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-- Scaling closure of `IsBigOInvPow p` by a bounded sequence. -/
theorem isBigOInvPow_mul_bounded {p : ℝ} {a b : ℕ → ℝ} (ha : IsBigOInvPow p a)
    (hb : ∃ C ≥ 0, ∀ n : ℕ, 1 ≤ n → |b n| ≤ C) :
    IsBigOInvPow p (fun n ↦ b n * a n) := by
  obtain ⟨K, hK, hKa⟩ := ha; obtain ⟨C, hC, hCb⟩ := hb
  refine ⟨max C 1 * K, mul_pos (lt_max_of_lt_right zero_lt_one) hK, fun n hn ↦ ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul ((hCb n hn).trans (le_max_left C 1)) (hKa n hn) (abs_nonneg _)
    (le_trans hC (le_max_left C 1))

/-- Sum closure of `IsBigOInvPow p`. -/
theorem isBigOInvPow_add {p : ℝ} {a b : ℕ → ℝ} (ha : IsBigOInvPow p a) (hb : IsBigOInvPow p b) :
    IsBigOInvPow p (fun n ↦ a n + b n) := by
  obtain ⟨K₁, hK₁, h1⟩ := ha; obtain ⟨K₂, hK₂, h2⟩ := hb
  refine ⟨K₁ + K₂, add_pos hK₁ hK₂, fun n hn ↦ (abs_add_le _ _).trans ?_⟩
  rw [add_mul]; exact add_le_add (h1 n hn) (h2 n hn)

/-- Transitivity of `EqAddBigOInvPow p`. -/
theorem eqAddBigOInvPow_trans {p : ℝ} {a b c : ℕ → ℝ}
    (hab : EqAddBigOInvPow p a b) (hbc : EqAddBigOInvPow p b c) :
    EqAddBigOInvPow p a c := by
  simpa [EqAddBigOInvPow, sub_add_sub_cancel] using isBigOInvPow_add hab hbc

end BigONotation

/-! ### 2. 2D-to-1D Embedding Under Assumption H (`(A.1)`–`(A.5)`, `(A.23)`–`(A.27)`) -/

section LongitudinalEmbedding

/-- Collinear `TrafficState n` embedding of longitudinal positions `x` and speeds `v` along
the centerline `y_i = 0`, `θ_i = 0`. -/
def lineState {n : ℕ} (x v : Fin n → ℝ) : TrafficState n :=
  mkTrafficState x (fun _ ↦ 0) (fun _ ↦ 0) v

lemma lineState_def {n : ℕ} (x v : Fin n → ℝ) :
    lineState x v = mkTrafficState x (fun _ ↦ 0) (fun _ ↦ 0) v := by rfl

@[simp, grind =] theorem posX_lineState {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    posX (lineState x v) i = x i := by simp [lineState_def]
@[simp, grind =] theorem posY_lineState {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    posY (lineState x v) i = 0 := by simp [lineState_def]
@[simp, grind =] theorem heading_lineState {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    heading (lineState x v) i = 0 := by simp [lineState_def]
@[simp, grind =] theorem speed_lineState {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    speed (lineState x v) i = v i := by simp [lineState_def]

private lemma ellipticalDist_lineState {n : ℕ} (G : RoadGeometry n) (x v : Fin n → ℝ)
    (i j : Fin n) : ellipticalDist G (lineState x v) i j = |x i - x j| := by
  simp [ellipticalDist_def, ellipticalDistSq_def, Real.sqrt_sq_eq_abs]

private lemma line_ordered_lt {n : ℕ} {x : Fin n → ℝ}
    (hx_ord : ∀ (i : Fin n) (hi : 0 < i.val), x ⟨i.val - 1, by have := i.isLt; omega⟩ > x i) :
    ∀ {a b : Fin n}, a.val < b.val → x b < x a := by
  have key : ∀ k : ℕ, ∀ (a b : Fin n), b.val = a.val + k → 1 ≤ k → x b < x a := by
    intro k; induction k with
    | zero => intro _ _ _ hk; omega
    | succ k ih =>
      intro a b hab _
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · have hb_pos : 0 < b.val := by omega
        have ha_eq : a = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        simpa [ha_eq] using hx_ord b hb_pos
      · let c : Fin n := ⟨a.val + k, by have := b.isLt; omega⟩
        have hb_pos : 0 < b.val := by omega
        have hstep := hx_ord b hb_pos
        have hc_eq : c = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp [c]; omega)
        rw [← hc_eq] at hstep
        exact hstep.trans (ih a c rfl hk)
  intro a b hab
  exact key (b.val - a.val) a b (by omega) (by omega)

private lemma line_ordered_gap {n : ℕ} {L : ℝ} {x : Fin n → ℝ}
    (hx_ord : ∀ (i : Fin n) (hi : 0 < i.val), x ⟨i.val - 1, by have := i.isLt; omega⟩ > x i)
    (h : ∀ (i : Fin n) (hi : 0 < i.val), L < (n : ℝ) * interSpacing x i hi) :
    ∀ {a b : Fin n}, a.val < b.val → L < (n : ℝ) * (x a - x b) := by
  have key : ∀ k : ℕ, ∀ (a b : Fin n), b.val = a.val + k → 1 ≤ k → L < (n : ℝ) * (x a - x b) := by
    intro k; induction k with
    | zero => intro _ _ _ hk; omega
    | succ k ih =>
      intro a b hab _
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
      · have hb_pos : 0 < b.val := by omega
        have ha_eq : a = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp; omega)
        simpa [ha_eq, interSpacing_apply] using h b hb_pos
      · let c : Fin n := ⟨a.val + k, by have := b.isLt; omega⟩
        have hc1 := ih a c rfl hk
        have hb_pos : 0 < b.val := by omega
        have hstep := hx_ord b hb_pos
        have hc_eq : c = ⟨b.val - 1, by have := b.isLt; omega⟩ := Fin.ext (by dsimp [c]; omega)
        rw [← hc_eq] at hstep
        have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) b.isLt)
        nlinarith [mul_pos hn (sub_pos.mpr hstep)]
  intro a b hab
  exact key (b.val - a.val) a b (by omega) (by omega)

/-- Under uniform spacing threshold `G.L i j = L / n`, `lineState x v ∈ roadDomain G` iff
`(x, v) ∈ lineDomain n L G.vMax` for strictly decreasing vehicle positions `x`. -/
theorem lineState_mem_roadDomain_iff {n : ℕ} {G : RoadGeometry n} (hG : IsAdmissibleRoad G)
    {L : ℝ} (hGL : ∀ i j, i ≠ j → G.L i j = L / n)
    {x : Fin n → ℝ}
    (hx_ord : ∀ (i : Fin n) (hi : 0 < i.val), x ⟨i.val - 1, by have := i.isLt; omega⟩ > x i)
    (v : Fin n → ℝ) :
    lineState x v ∈ roadDomain G ↔ (x, v) ∈ lineDomain n L G.vMax := by
  have hv_box : (∀ i, v i ∈ Ioo 0 G.vMax) ↔ lineState x v ∈ stateBox G := by
    rw [mem_stateBox_iff]; constructor
    · intro hv i
      rw [posY_lineState, heading_lineState, speed_lineState]
      exact ⟨neg_lt_zero.mpr hG.roadHalfWidth_pos, hG.roadHalfWidth_pos,
        neg_lt_zero.mpr hG.phi_pos, hG.phi_pos, (hv i).1, (hv i).2⟩
    · intro hb i
      have hbi := hb i
      rw [speed_lineState] at hbi
      exact ⟨hbi.2.2.2.2.1, hbi.2.2.2.2.2⟩
  rw [mem_roadDomain_iff, mem_lineDomain_iff, ← hv_box]
  refine and_congr_right fun _ ↦ ⟨fun h i hi ↦ ?_, fun h i j hij ↦ ?_⟩
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hi i.isLt)
    let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hij : i ≠ j := by intro heq; have := congrArg Fin.val heq; simp [j] at this; omega
    have hlt := h i j hij
    rw [hGL i j hij, ellipticalDist_lineState] at hlt
    rw [interSpacing_apply]
    change L < (n : ℝ) * (x j - x i)
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (hx_ord i hi))] at hlt
    simpa [mul_comm] using (div_lt_iff₀ hn).mp hlt
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
    rw [hGL i j hij, ellipticalDist_lineState, div_lt_iff₀ hn, mul_comm _ (n : ℝ)]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij_lt | hji_lt
    · rw [abs_of_pos (sub_pos.mpr (line_ordered_lt hx_ord hij_lt))]
      exact line_ordered_gap hx_ord h hij_lt
    · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (line_ordered_lt hx_ord hji_lt))]
      exact line_ordered_gap hx_ord h hji_lt

private lemma deriv_scaled_V_eq {n : ℕ} {Φ : ℝ → ℝ} {V : ℝ → ℝ}
    (hV : ∀ d, V d = Φ ((n : ℝ) * d)) (d : ℝ) :
    deriv V d = (n : ℝ) * deriv Φ ((n : ℝ) * d) := by
  have hfun : V = (fun u ↦ Φ ((n : ℝ) * u)) := funext hV
  rw [hfun]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    by_cases hΦ : DifferentiableAt ℝ Φ ((n : ℝ) * d)
    · have hc := (hΦ.hasDerivAt.comp d ((hasDerivAt_id' d).const_mul (n : ℝ))).deriv
      simpa [Function.comp_def, mul_comm] using hc
    · have hnot : ¬ DifferentiableAt ℝ (fun u ↦ Φ ((n : ℝ) * u)) d := by
        intro hd
        have hd' : DifferentiableAt ℝ (fun u ↦ Φ ((n : ℝ) * u)) (((n : ℝ) * d) / (n : ℝ)) := by
          rwa [mul_div_cancel_left₀ _ hn_ne]
        have hcomp : DifferentiableAt ℝ ((fun u ↦ Φ ((n : ℝ) * u)) ∘ fun y : ℝ ↦ y / (n : ℝ))
            ((n : ℝ) * d) :=
          hd'.comp ((n : ℝ) * d) (differentiableAt_id.div_const (n : ℝ))
        have hinv : ((fun u ↦ Φ ((n : ℝ) * u)) ∘ fun y : ℝ ↦ y / (n : ℝ)) = Φ := by
          ext y; change Φ ((n : ℝ) * (y / (n : ℝ))) = Φ y; rw [mul_div_cancel₀ _ hn_ne]
        rw [hinv] at hcomp; exact hΦ hcomp
      rw [deriv_zero_of_not_differentiableAt hΦ, deriv_zero_of_not_differentiableAt hnot, mul_zero]

private lemma line_longForce_eq_neg_microLineForce {n : ℕ} (G : RoadGeometry n)
    (P : CruisePotentials n) {L lam : ℝ} (hL_pos : 0 < L) (hlam2L : lam < 2 * L)
    (hGL : ∀ i j, i ≠ j → G.L i j = L / n) {Φ K g₁ : ℝ → ℝ}
    (hΦ_cut : ∀ d ≥ lam, deriv Φ d = 0) (hK_cut : ∀ d ≥ lam, K d = 0)
    (hV : ∀ i j d, P.V i j d = Φ ((n : ℝ) * d))
    (hK : ∀ i j d, P.kappa i j d = (n : ℝ) ^ 2 * K ((n : ℝ) * d))
    {x v : Fin n → ℝ}
    (hx_ord : ∀ (i : Fin n) (hi : 0 < i.val), x ⟨i.val - 1, by have := i.isLt; omega⟩ > x i)
    (hw : lineState x v ∈ roadDomain G) (hG : IsAdmissibleRoad G) (i : Fin n) :
    -longForce G P (lineState x v) i +
        viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k)) (lineState x v) i =
      microLineForce Φ K g₁ x v i := by
  have hdom : (x, v) ∈ lineDomain n L G.vMax :=
    (lineState_mem_roadDomain_iff hG hGL hx_ord v).mp hw
  have hcol := allPairsLineForce_eq_microLineForce (g := g₁) hL_pos hlam2L hΦ_cut hK_cut hdom i
  rw [← hcol, longForce_def, viscCoupling_def, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hd : deriv (P.V i j) |x i - x j| = (n : ℝ) * deriv Φ ((n : ℝ) * |x i - x j|) :=
    deriv_scaled_V_eq (hV i j) |x i - x j|
  rw [ellipticalDist_lineState, posX_lineState, posX_lineState, heading_lineState,
    heading_lineState, speed_lineState, speed_lineState, Real.cos_zero, mul_one, mul_one,
    hd, hK i j]; ring

private lemma line_lat_and_steer_zero {n : ℕ} (G : RoadGeometry n) (P : CruisePotentials n)
    (f₂ g₂ : ℝ → ℝ) (hf₂ : f₂ 0 = 0) (hU0 : ∀ i, deriv (P.U i) 0 = 0)
    (x v : Fin n → ℝ) (i : Fin n) :
    latForce G P (lineState x v) i = 0 ∧
      viscCoupling G P g₂ (fun s k ↦ speed s k * Real.sin (heading s k)) (lineState x v) i = 0 ∧
      deriv (P.U i) (posY (lineState x v) i) = 0 ∧
      f₂ (speed (lineState x v) i * Real.sin (heading (lineState x v) i)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [latForce_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  · rw [viscCoupling_def]; exact Finset.sum_eq_zero fun j _ ↦ by simp
  · simp [hU0 i]
  · simp [hf₂]

/-- Under Assumption H (`G.L = L / n`, `P.V = Φ(n ·)`, `P.kappa = n^2 K(n ·)`, `f₂ 0 = 0`,
`U_i'(0) = 0`), a collinear curve `w t = lineState (x t) (v t)` with ordered vehicles solves the
2D closed-loop PRCC bicycle ODE on `Ioi 0` iff `(x, v)` solves `IsMicroLinePRCCSol`. -/
theorem isBicycleTrajectoryOn_line_prcc_iff {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) {L lam : ℝ} (hL_pos : 0 < L) (hlam2L : lam < 2 * L)
    (hGL : ∀ i j, i ≠ j → G.L i j = L / n)
    {Φ K f₁ f₂ g₁ g₂ : ℝ → ℝ} (hΦ_cut : ∀ d ≥ lam, deriv Φ d = 0) (hK_cut : ∀ d ≥ lam, K d = 0)
    (hV : ∀ i j d, P.V i j d = Φ ((n : ℝ) * d))
    (hK : ∀ i j d, P.kappa i j d = (n : ℝ) ^ 2 * K ((n : ℝ) * d))
    (hf₂0 : f₂ 0 = 0) (hU0 : ∀ i, deriv (P.U i) 0 = 0) (A b : ℝ)
    {x v : ℝ → Fin n → ℝ}
    (hx_ord : ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      x t ⟨i.val - 1, by have := i.isLt; omega⟩ > x t i) :
    IsBicycleTrajectoryOn G (fun t ↦ lineState (x t) (v t))
        (fun t ↦ prccSteer G P A b f₁ f₂ g₁ g₂ (lineState (x t) (v t)))
        (fun t ↦ prccAccel G P f₁ g₁ (lineState (x t) (v t))) (Ioi 0) ↔
      IsMicroLinePRCCSol L G.vMax G.vStar Φ K f₁ g₁ x v := by
  rw [isBicycleTrajectoryOn_iff, isMicroLinePRCCSol_iff]
  constructor
  · intro h
    refine ⟨fun t ht ↦ (lineState_mem_roadDomain_iff hG hGL (hx_ord t ht) (v t)).mp
        (h t ht).1, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
    · simpa using (h t ht).2 i |>.1
    · have hw := (h t ht).1
      have hvd := ((h t ht).2 i).2.2.2
      have hq_pos := (prccQ_pos_and_inv_le hG hw i).1
      have hq_eq : prccQ G.vMax G.vStar (speed (lineState (x t) (v t)) i)
          (heading (lineState (x t) (v t)) i) = macroQ G.vMax G.vStar (v t i) := by
        simp only [prccQ_def, macroQ_def, speed_lineState, heading_lineState, Real.cos_zero,
          mul_one]; ring
      rw [prccAccel_def, hq_eq] at hvd
      have hforce := line_longForce_eq_neg_microLineForce (g₁ := g₁) G P hL_pos hlam2L hGL hΦ_cut
        hK_cut hV hK (hx_ord t ht) hw hG i
      have hq_ne : macroQ G.vMax G.vStar (v t i) ≠ 0 := (hq_eq ▸ hq_pos).ne'
      have hvd' : HasDerivAt (fun τ ↦ v τ i)
          (1 / macroQ G.vMax G.vStar (v t i) *
            (prccLongTerm G P f₁ g₁ (lineState (x t) (v t)) i -
              longForce G P (lineState (x t) (v t)) i)) t := by
        simpa only [speed_lineState] using hvd
      refine ⟨hvd'.differentiableAt, ?_⟩
      rw [hvd'.deriv]
      have hl : prccLongTerm G P f₁ g₁ (lineState (x t) (v t)) i -
          longForce G P (lineState (x t) (v t)) i =
          -f₁ (v t i - G.vStar) + microLineForce Φ K g₁ (x t) (v t) i := by
        rw [prccLongTerm_def, speed_lineState, heading_lineState, Real.cos_zero, mul_one,
          ← hforce]; ring
      rw [hl]; field_simp [hq_ne]
  · intro ⟨hdom, hx, hv⟩ t ht
    have hw : lineState (x t) (v t) ∈ roadDomain G :=
      (lineState_mem_roadDomain_iff hG hGL (hx_ord t ht) (v t)).mpr (hdom t ht)
    refine ⟨hw, fun i ↦ ?_⟩
    obtain ⟨hlat0, hvisc0, hU0', hf₂0'⟩ := line_lat_and_steer_zero G P f₂ g₂ hf₂0 hU0 (x t) (v t) i
    have hforce := line_longForce_eq_neg_microLineForce (g₁ := g₁) G P hL_pos hlam2L hGL hΦ_cut
      hK_cut hV hK (hx_ord t ht) hw hG i
    have hq_pos := (prccQ_pos_and_inv_le hG hw i).1
    have hq_eq : prccQ G.vMax G.vStar (v t i) 0 = macroQ G.vMax G.vStar (v t i) := by
      simp only [prccQ_def, macroQ_def, Real.cos_zero, mul_one]; ring
    have hq_ne : macroQ G.vMax G.vStar (v t i) ≠ 0 := by
      have := hq_pos; simp only [speed_lineState, heading_lineState, hq_eq] at this; exact this.ne'
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hx t ht i
    · simpa using hasDerivAt_const t (0 : ℝ)
    · have hsteer : prccSteer G P A b f₁ f₂ g₁ g₂ (lineState (x t) (v t)) i = 0 := by
        rw [prccSteer_def, prccLatTerm_def, prccAlpha_def]
        rw [hvisc0, hU0', hf₂0', hlat0]; simp
      simpa [hsteer] using hasDerivAt_const t (0 : ℝ)
    · have hacc : prccAccel G P f₁ g₁ (lineState (x t) (v t)) i =
          deriv (fun τ ↦ v τ i) t := by
        rw [prccAccel_def, speed_lineState, heading_lineState, hq_eq, prccLongTerm_def,
          speed_lineState, heading_lineState, Real.cos_zero, mul_one]
        have heq := (hv t ht i).2
        rw [← hforce] at heq
        have hsub : -f₁ (v t i - G.vStar) + (-longForce G P (lineState (x t) (v t)) i +
            viscCoupling G P g₁ (fun s k ↦ speed s k * Real.cos (heading s k))
              (lineState (x t) (v t)) i) =
            -f₁ (v t i - G.vStar) + viscCoupling G P g₁
              (fun s k ↦ speed s k * Real.cos (heading s k)) (lineState (x t) (v t)) i -
              longForce G P (lineState (x t) (v t)) i := by ring
        rw [hsub] at heq; rw [← heq]; field_simp [hq_ne]
      simpa [hacc] using (hv t ht i).1.hasDerivAt

/-- Under Assumption H (`G.L = L / n`, `P.V = Φ(n ·)`, `P.kappa = n^2 K(n ·)`, `U_i'(0) = 0`), a
collinear curve `w t = lineState (x t) (v t)` with ordered vehicles solves the 2D closed-loop NCC
bicycle ODE on `Ioi 0` iff `(x, v)` solves `IsMicroLineNCCSol`. -/
theorem isBicycleTrajectoryOn_line_ncc_iff {n : ℕ} {G : RoadGeometry n} {P : CruisePotentials n}
    (hG : IsAdmissibleRoad G) {L lam : ℝ} (hL_pos : 0 < L) (hlam2L : lam < 2 * L)
    (hGL : ∀ i j, i ≠ j → G.L i j = L / n)
    {Φ K r g₁ g₂ : ℝ → ℝ} (hΦ_cut : ∀ d ≥ lam, deriv Φ d = 0) (hK_cut : ∀ d ≥ lam, K d = 0)
    (hV : ∀ i j d, P.V i j d = Φ ((n : ℝ) * d))
    (hK : ∀ i j d, P.kappa i j d = (n : ℝ) ^ 2 * K ((n : ℝ) * d))
    (hU0 : ∀ i, deriv (P.U i) 0 = 0) (A b μ₁ γ : ℝ)
    {x v : ℝ → Fin n → ℝ}
    (hx_ord : ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      x t ⟨i.val - 1, by have := i.isLt; omega⟩ > x t i) :
    IsBicycleTrajectoryOn G (fun t ↦ lineState (x t) (v t))
        (fun t ↦ nccSteer G P A b μ₁ γ r g₁ g₂ (lineState (x t) (v t)))
        (fun t ↦ nccAccel G P γ r g₁ (lineState (x t) (v t))) (Ioi 0) ↔
      IsMicroLineNCCSol L G.vMax G.vStar γ Φ K r g₁ x v := by
  rw [isBicycleTrajectoryOn_iff, isMicroLineNCCSol_iff]
  have hacc_eq : ∀ t > 0, ∀ i, lineState (x t) (v t) ∈ roadDomain G →
      nccAccel G P γ r g₁ (lineState (x t) (v t)) i =
        -(γ + macroRelaxGain G.vMax G.vStar r (microLineForce Φ K g₁ (x t) (v t) i)) *
          (v t i - G.vStar) + microLineForce Φ K g₁ (x t) (v t) i := by
    intro t ht i hw
    have hforce := line_longForce_eq_neg_microLineForce (g₁ := g₁) G P hL_pos hlam2L hGL hΦ_cut
      hK_cut hV hK (hx_ord t ht) hw hG i
    have hΛ : nccLambda G P g₁ (lineState (x t) (v t)) i =
        -microLineForce Φ K g₁ (x t) (v t) i := by
      rw [nccLambda_def, ← hforce]; ring
    rw [nccAccel_def, nccGainK_def, hΛ, macroRelaxGain_def]
    simp only [heading_lineState, speed_lineState, Real.cos_zero, mul_one, one_div, inv_one,
      neg_neg]
    ring
  constructor
  · intro h
    refine ⟨fun t ht ↦ (lineState_mem_roadDomain_iff hG hGL (hx_ord t ht) (v t)).mp
        (h t ht).1, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
    · simpa using (h t ht).2 i |>.1
    · have hvd := ((h t ht).2 i).2.2.2
      simp only [speed_lineState] at hvd
      rwa [hacc_eq t ht i (h t ht).1] at hvd
  · intro ⟨hdom, hx, hv⟩ t ht
    have hw : lineState (x t) (v t) ∈ roadDomain G :=
      (lineState_mem_roadDomain_iff hG hGL (hx_ord t ht) (v t)).mpr (hdom t ht)
    refine ⟨hw, fun i ↦ ?_⟩
    obtain ⟨hlat0, hvisc0, hU0', _⟩ := line_lat_and_steer_zero G P id g₂ rfl hU0 (x t) (v t) i
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using hx t ht i
    · simpa using hasDerivAt_const t (0 : ℝ)
    · have hsteer : nccSteer G P A b μ₁ γ r g₁ g₂ (lineState (x t) (v t)) i = 0 := by
        rw [nccSteer_def, nccLatTerm_def]
        rw [hvisc0, hU0', hlat0]; simp
      simpa [hsteer] using hasDerivAt_const t (0 : ℝ)
    · simpa [hacc_eq t ht i hw] using hv t ht i

end LongitudinalEmbedding

/-! ### 3. Iterated Integral Remainder Bounds and Continuity Limit (`(A.10)` → `(4.3)`) -/

section ContinuityLimit

/-- Double-integral bound `|∫ l in a..b, ∫ r in a..l, f r| ≤ (1 / 2) * M * |b - a|^2` when
`|f r| ≤ M` on `uIcc a b`. -/
theorem bound_double_integral {f : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (uIcc a b)) (hf_bd : ∀ r ∈ uIcc a b, |f r| ≤ M) :
    |∫ l in a..b, ∫ r in a..l, f r| ≤ (1 / 2 : ℝ) * M * |b - a| ^ 2 := by
  have hab_norm : ‖∫ l in a..b, ∫ r in a..l, f r‖ ≤
      |∫ l in a..b, ‖∫ r in a..l, f r‖| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_abs_integral_norm (a := a) (b := b)
        (f := fun l ↦ ∫ r in a..l, f r)
  have hinner : ∀ l ∈ uIcc a b, ‖∫ r in a..l, f r‖ ≤ M * |l - a| := fun l hl ↦ by
    have hsub := Set.uIcc_subset_uIcc_left hl
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := a) (b := l)
      (f := f) fun r hr ↦ by simpa [Real.norm_eq_abs] using hf_bd r (hsub (Set.uIoc_subset_uIcc hr))
    simpa [Real.norm_eq_abs] using hbd
  have hc_in : ContinuousOn (fun l ↦ ∫ r in a..l, f r) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval
      (hf_cont.integrableOn_compact (μ := volume) isCompact_uIcc)
  have hc_bd : ContinuousOn (fun l ↦ M * |l - a|) (uIcc a b) :=
    continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).abs)
  have hnorm_le : |∫ l in a..b, ‖∫ r in a..l, f r‖| ≤ |∫ l in a..b, M * (|l - a|)| := by
    rcases le_total a b with hab | hba
    · have hint1 : 0 ≤ ∫ l in a..b, ‖∫ r in a..l, f r‖ :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
      have hint2 : 0 ≤ ∫ l in a..b, M * |l - a| :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
      rw [abs_of_nonneg hint1, abs_of_nonneg hint2]
      exact intervalIntegral.integral_mono_on hab hc_in.norm.intervalIntegrable
        hc_bd.intervalIntegrable fun l hl ↦ hinner l (by rwa [Set.uIcc_of_le hab])
    · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, abs_neg, abs_neg]
      have hint1 : 0 ≤ ∫ l in b..a, ‖∫ r in a..l, f r‖ :=
        intervalIntegral.integral_nonneg hba fun _ _ ↦ norm_nonneg _
      have hint2 : 0 ≤ ∫ l in b..a, M * |l - a| :=
        intervalIntegral.integral_nonneg hba fun _ _ ↦ by positivity
      rw [abs_of_nonneg hint1, abs_of_nonneg hint2]
      have hba_sub : uIcc b a ⊆ uIcc a b := by rw [Set.uIcc_comm]
      exact intervalIntegral.integral_mono_on hba (hc_in.norm.mono hba_sub).intervalIntegrable
        (hc_bd.mono hba_sub).intervalIntegrable fun l hl ↦
          hinner l (by rwa [Set.uIcc_of_ge hba])
  have hval : |∫ l in a..b, M * (|l - a|)| = (1 / 2 : ℝ) * M * |b - a| ^ 2 := by
    rcases le_total a b with hab | hba
    · have hcongr : EqOn (fun l ↦ M * |l - a|) (fun l ↦ M * (l - a)) (uIcc a b) := fun l hl ↦ by
        rw [Set.uIcc_of_le hab] at hl; change M * |l - a| = M * (l - a)
        rw [abs_of_nonneg (sub_nonneg.mpr hl.1)]
      have hd : ∀ l ∈ uIcc a b, HasDerivAt (fun x ↦ (1 / 2 : ℝ) * M * (x - a) ^ 2)
          (M * (l - a)) l := fun l _ ↦
        ((((hasDerivAt_id' l).sub_const a).pow 2).const_mul ((1 / 2 : ℝ) * M)).congr_deriv
          (by push_cast; ring)
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).intervalIntegrable)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        sub_zero]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hM, abs_pow]
    · rw [intervalIntegral.integral_symm b a, abs_neg]
      have hcongr : EqOn (fun l ↦ M * |l - a|) (fun l ↦ M * (a - l)) (uIcc b a) := fun l hl ↦ by
        rw [Set.uIcc_of_le hba] at hl; change M * |l - a| = M * (a - l)
        rw [abs_of_nonpos (sub_nonpos.mpr hl.2)]; ring
      have hd : ∀ l ∈ uIcc b a, HasDerivAt (fun x ↦ -(1 / 2 : ℝ) * M * (a - x) ^ 2)
          (M * (a - l)) l := fun l _ ↦ by
        have hin : HasDerivAt (fun x : ℝ ↦ a - x) (-1) l :=
          ((hasDerivAt_const l a).sub (hasDerivAt_id' l)).congr_deriv (by ring)
        exact ((hin.pow 2).const_mul (-(1 / 2 : ℝ) * M)).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).intervalIntegrable)]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_sub]
      rw [abs_neg, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        abs_of_nonneg hM, abs_sub_comm, abs_pow]
  simpa [Real.norm_eq_abs] using hab_norm.trans (hnorm_le.trans_eq hval)

/-- Triple-integral bound `|∫ l in a..b, ∫ r in a..l, ∫ ξ in a..r, f ξ| ≤ (1 / 6) * M * |b - a|^3`
when `|f ξ| ≤ M` on `uIcc a b`. -/
theorem bound_triple_integral {f : ℝ → ℝ} {a b M : ℝ} (hM : 0 ≤ M)
    (hf_cont : ContinuousOn f (uIcc a b)) (hf_bd : ∀ r ∈ uIcc a b, |f r| ≤ M) :
    |∫ l in a..b, ∫ r in a..l, ∫ ξ in a..r, f ξ| ≤ (1 / 6 : ℝ) * M * |b - a| ^ 3 := by
  have hab_norm : ‖∫ l in a..b, ∫ r in a..l, ∫ ξ in a..r, f ξ‖ ≤
      |∫ l in a..b, ‖∫ r in a..l, ∫ ξ in a..r, f ξ‖| := by
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_abs_integral_norm (a := a) (b := b)
        (f := fun l ↦ ∫ r in a..l, ∫ ξ in a..r, f ξ)
  have hinner : ∀ l ∈ uIcc a b,
      ‖∫ r in a..l, ∫ ξ in a..r, f ξ‖ ≤ (1 / 2 : ℝ) * M * |l - a| ^ 2 := fun l hl ↦ by
    have hsub := Set.uIcc_subset_uIcc_left hl
    simpa [Real.norm_eq_abs] using
      bound_double_integral hM (hf_cont.mono hsub) fun r hr ↦ hf_bd r (hsub hr)
  have hc_1 : ContinuousOn (fun r ↦ ∫ ξ in a..r, f ξ) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval
      (hf_cont.integrableOn_compact (μ := volume) isCompact_uIcc)
  have hc_2 : ContinuousOn (fun l ↦ ∫ r in a..l, ∫ ξ in a..r, f ξ) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval
      (hc_1.integrableOn_compact (μ := volume) isCompact_uIcc)
  have hc_bd : ContinuousOn (fun l ↦ (1 / 2 : ℝ) * M * |l - a| ^ 2) (uIcc a b) :=
    continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).abs).pow 2)
  have hnorm_le : |∫ l in a..b, ‖∫ r in a..l, ∫ ξ in a..r, f ξ‖| ≤
      |∫ l in a..b, (1 / 2 : ℝ) * M * |l - a| ^ 2| := by
    rcases le_total a b with hab | hba
    · have hint1 : 0 ≤ ∫ l in a..b, ‖∫ r in a..l, ∫ ξ in a..r, f ξ‖ :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
      have hint2 : 0 ≤ ∫ l in a..b, (1 / 2 : ℝ) * M * |l - a| ^ 2 :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity
      rw [abs_of_nonneg hint1, abs_of_nonneg hint2]
      exact intervalIntegral.integral_mono_on hab hc_2.norm.intervalIntegrable
        hc_bd.intervalIntegrable fun l hl ↦ hinner l (by rwa [Set.uIcc_of_le hab])
    · rw [intervalIntegral.integral_symm b a, intervalIntegral.integral_symm b a, abs_neg, abs_neg]
      have hint1 : 0 ≤ ∫ l in b..a, ‖∫ r in a..l, ∫ ξ in a..r, f ξ‖ :=
        intervalIntegral.integral_nonneg hba fun _ _ ↦ norm_nonneg _
      have hint2 : 0 ≤ ∫ l in b..a, (1 / 2 : ℝ) * M * |l - a| ^ 2 :=
        intervalIntegral.integral_nonneg hba fun _ _ ↦ by positivity
      rw [abs_of_nonneg hint1, abs_of_nonneg hint2]
      have hba_sub : uIcc b a ⊆ uIcc a b := by rw [Set.uIcc_comm]
      exact intervalIntegral.integral_mono_on hba (hc_2.norm.mono hba_sub).intervalIntegrable
        (hc_bd.mono hba_sub).intervalIntegrable fun l hl ↦
          hinner l (by rwa [Set.uIcc_of_ge hba])
  have hval : |∫ l in a..b, (1 / 2 : ℝ) * M * |l - a| ^ 2| = (1 / 6 : ℝ) * M * |b - a| ^ 3 := by
    have hcongr : EqOn (fun l ↦ (1 / 2 : ℝ) * M * |l - a| ^ 2)
        (fun l ↦ (1 / 2 : ℝ) * M * (l - a) ^ 2) (uIcc a b) := fun l _ ↦ by
      change (1 / 2 : ℝ) * M * |l - a| ^ 2 = (1 / 2 : ℝ) * M * (l - a) ^ 2; rw [sq_abs]
    have hc_poly : ContinuousOn (fun l ↦ (1 / 2 : ℝ) * M * (l - a) ^ 2) (uIcc a b) :=
      continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2)
    have hd : ∀ l ∈ uIcc a b, HasDerivAt (fun x ↦ (1 / 6 : ℝ) * M * (x - a) ^ 3)
        ((1 / 2 : ℝ) * M * (l - a) ^ 2) l := fun l _ ↦
      ((((hasDerivAt_id' l).sub_const a).pow 3).const_mul ((1 / 6 : ℝ) * M)).congr_deriv
        (by push_cast; ring)
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc_poly.intervalIntegrable]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6), abs_of_nonneg hM, abs_pow]
  simpa [Real.norm_eq_abs] using hab_norm.trans (hnorm_le.trans_eq hval)

/-- Uniform $O(n^{-1})$ residual estimate for the interpolated continuity equation `\eqref{A.10}`
along the `i`-th vehicle trajectory whenever `|∂²_x v| ≤ M_v2`. -/
theorem interp_continuity_residual_bound {n : ℕ} {m L vMax t M_v2 : ℝ} (hm : 0 < m)
    (hL : 0 ≤ L) (hMv2 : 0 ≤ M_v2) {x v_vec : ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ}
    (ht : 0 < t) (hdom : (x t, v_vec t) ∈ lineDomain n L vMax) (i : Fin n) (hi : 0 < i.val)
    (hx_prev : HasDerivAt (fun τ ↦ x τ ⟨i.val - 1, by have := i.isLt; omega⟩)
      (v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩) t)
    (hx_cur : HasDerivAt (fun τ ↦ x τ i) (v_vec t i) t)
    (hρ_diff : DifferentiableAt ℝ (Function.uncurry ρ) (t, x t i))
    (hρ_interp : ∀ τ > 0, ρ τ (x τ i) = m / ((n : ℝ) * interSpacing (x τ) i hi))
    (hv_prev : v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) =
      v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩)
    (hv_cur : v t (x t i) = v_vec t i)
    (hU : IsOpen U) (hsub : uIcc (x t i) (x t i + interSpacing (x t) i hi) ⊆ U)
    (hρ_x : DifferentiableAt ℝ (ρ t) (x t i)) (hv_reg : ContDiffOn ℝ 2 (v t) U)
    (hv2_bd : ∀ r ∈ uIcc (x t i) (x t i + interSpacing (x t) i hi),
      |deriv (deriv (v t)) r| ≤ M_v2) :
    |deriv (fun τ ↦ ρ τ (x t i)) t + deriv (fun ξ ↦ ρ t ξ * v t ξ) (x t i)| ≤
      (m * M_v2 / 2) * (n : ℝ) ^ (-1 : ℝ) := by
  have hcont := interp_continuity_integral_identity hL ht hdom i hi hx_prev hx_cur hρ_diff
    hρ_interp hv_prev hv_cur hU hsub hv_reg
  set s := interSpacing (x t) i hi
  have hs_pos : 0 < s := interSpacing_pos_of_mem_lineDomain hL hdom i hi
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hi i.isLt)
  have hv_x : DifferentiableAt ℝ (v t) (x t i) :=
    (hv_reg.contDiffAt (hU.mem_nhds (hsub Set.left_mem_uIcc))).differentiableAt (by norm_num)
  have hprod : deriv (fun ξ ↦ ρ t ξ * v t ξ) (x t i) =
      deriv (ρ t) (x t i) * v t (x t i) + ρ t (x t i) * deriv (v t) (x t i) :=
    (hρ_x.hasDerivAt.mul hv_x.hasDerivAt).deriv
  have hres : deriv (fun τ ↦ ρ τ (x t i)) t + deriv (fun ξ ↦ ρ t ξ * v t ξ) (x t i) =
      -(ρ t (x t i) / s) *
        ∫ l in (x t i)..(x t i + s), ∫ r in (x t i)..l, deriv (deriv (v t)) r := by
    have h1 := hcont.1.trans hcont.2
    rw [hprod]; linear_combination h1
  have hv2_cont : ContinuousOn (deriv (deriv (v t))) (uIcc (x t i) (x t i + s)) := by
    have hd1 : ContDiffOn ℝ 1 (deriv (v t)) U := hv_reg.deriv_of_isOpen hU (by norm_num)
    have hd2 : ContDiffOn ℝ 0 (deriv (deriv (v t))) U := hd1.deriv_of_isOpen hU (by norm_num)
    exact hd2.continuousOn.mono hsub
  have hint := bound_double_integral hMv2 hv2_cont hv2_bd
  rw [show x t i + s - x t i = s by ring, abs_of_pos hs_pos] at hint
  have hρ_pos : 0 < ρ t (x t i) := by
    rw [hρ_interp t ht]; exact div_pos hm (mul_pos hn_pos hs_pos)
  have hρ_mul : ρ t (x t i) * s = m / (n : ℝ) := by
    rw [hρ_interp t ht]; change (m / (↑n * s)) * s = m / ↑n
    field_simp [hn_pos.ne', hs_pos.ne']
  rw [hres, abs_mul, abs_neg, abs_of_pos (div_pos hρ_pos hs_pos)]
  calc (ρ t (x t i) / s) * |∫ l in (x t i)..(x t i + s), ∫ r in (x t i)..l, deriv (deriv (v t)) r|
      ≤ (ρ t (x t i) / s) * ((1 / 2 : ℝ) * M_v2 * s ^ 2) :=
        mul_le_mul_of_nonneg_left hint (div_pos hρ_pos hs_pos).le
    _ = (1 / 2 : ℝ) * (ρ t (x t i) * s) * M_v2 := by field_simp [hs_pos.ne']
    _ = (m * M_v2 / 2) * (n : ℝ) ^ (-1 : ℝ) := by
        rw [hρ_mul, Real.rpow_neg_one]; ring

/-- Choosing a shifted interior index `j_n` with `0 < j_n` and `j_n + 1 < n` at distance `≤ 1`
in index from any `i_n : Fin n` for `n ≥ 3`. -/
theorem exists_interior_fin_near {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    ∃ j : Fin n, 0 < j.val ∧ j.val + 1 < n ∧ |((i.val : ℝ) - (j.val : ℝ))| ≤ 1 := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, by omega⟩, Nat.zero_lt_one, by dsimp; omega, ?_⟩
    rw [h0]; simp
  · by_cases hR : i.val + 1 < n
    · exact ⟨i, Nat.pos_of_ne_zero h0, hR, by simp⟩
    · refine ⟨⟨n - 2, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have hi_eq : i.val = n - 1 := by have := i.isLt; omega
      have hcast : (i.val : ℝ) - ((n - 2 : ℕ) : ℝ) = 1 := by
        have : (i.val : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (by omega : i.val = n - 2 + 1)
        linarith
      rw [hcast, abs_one]

private lemma tendsto_subtype3_cast_atTop :
    Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ (n.1 : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp
    (Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨⟨max 3 N, le_max_left _ _⟩, fun _ hn ↦
      le_trans (le_max_right _ _) hn⟩)

/-- Given `x_{n, i_n}(t) → x` (for `n ≥ 3`) and uniform `O(n^{-1})` spacing bounds `n * s_k ≤ M_s`,
any nearby interior sequence `j_n` with `|i_n - j_n| ≤ 1` satisfies `x_{n, j_n}(t) → x`. -/
theorem tendsto_shifted_interior_seq {L vMax t M_s : ℝ} (hL : 0 ≤ L)
    {x_seq v_seq : (n : ℕ) → ℝ → Fin n → ℝ}
    (hdom : ∀ n ≥ 3, ∀ τ > 0, (x_seq n τ, v_seq n τ) ∈ lineDomain n L vMax)
    (ht : 0 < t)
    (hs_bd : ∀ n ≥ 3, ∀ (k : Fin n) (hk : 0 < k.val),
      (n : ℝ) * interSpacing (x_seq n t) k hk ≤ M_s)
    {x : ℝ} {i_seq : (n : ℕ) → 3 ≤ n → Fin n}
    (hi_tend : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2)) atTop (𝓝 x)) :
    ∃ j_seq : (n : ℕ) → 3 ≤ n → {j : Fin n // 0 < j.val ∧ j.val + 1 < n},
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (j_seq n.1 n.2).1) atTop (𝓝 x) := by
  classical
  let j_seq : (n : ℕ) → 3 ≤ n → {j : Fin n // 0 < j.val ∧ j.val + 1 < n} := fun n hn ↦
    let h := exists_interior_fin_near hn (i_seq n hn)
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
  have hj_diff : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦
      x_seq n.1 t (i_seq n.1 n.2) - x_seq n.1 t (j_seq n.1 n.2).1) atTop (𝓝 0) := by
    have hbd : ∀ n : {n : ℕ // 3 ≤ n},
        |x_seq n.1 t (i_seq n.1 n.2) - x_seq n.1 t (j_seq n.1 n.2).1| ≤
          max M_s 0 / n.1 := fun n ↦ by
      have hn := n.2
      have hn_pos : (0 : ℝ) < n.1 := by exact_mod_cast (by omega : 0 < n.1)
      let j := (j_seq n.1 hn).1
      have hjL : 0 < j.val := (j_seq n.1 hn).2.1
      have hj_spec := (exists_interior_fin_near hn (i_seq n.1 hn)).choose_spec
      change |x_seq n.1 t (i_seq n.1 hn) - x_seq n.1 t j| ≤ max M_s 0 / n.1
      rcases lt_trichotomy (i_seq n.1 hn).val j.val with hlt | heq | hgt
      · have hdist : j.val - (i_seq n.1 hn).val = 1 := by
          have h1 : (j.val : ℝ) - ((i_seq n.1 hn).val : ℝ) ≤ 1 := by
            have := (abs_le.mp hj_spec.2.2).1; linarith
          have hcast : ((j.val - (i_seq n.1 hn).val : ℕ) : ℝ) =
              (j.val : ℝ) - ((i_seq n.1 hn).val : ℝ) := Nat.cast_sub hlt.le
          have hle : j.val - (i_seq n.1 hn).val ≤ 1 := by exact_mod_cast (hcast ▸ h1)
          omega
        have hi_eq : i_seq n.1 hn = ⟨j.val - 1, by have := j.isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hs_pos := interSpacing_pos_of_mem_lineDomain hL (hdom n.1 hn t ht) j hjL
        have hs_le := hs_bd n.1 hn j hjL
        have hsub : x_seq n.1 t (i_seq n.1 hn) - x_seq n.1 t j =
            interSpacing (x_seq n.1 t) j hjL := by simp [hi_eq]
        rw [hsub, abs_of_pos hs_pos, le_div_iff₀ hn_pos, mul_comm]
        exact hs_le.trans (le_max_left _ _)
      · rw [Fin.ext heq, sub_self, abs_zero]
        exact div_nonneg (le_max_right _ _) hn_pos.le
      · have hdist : (i_seq n.1 hn).val - j.val = 1 := by
          have h1 : ((i_seq n.1 hn).val : ℝ) - (j.val : ℝ) ≤ 1 := (abs_le.mp hj_spec.2.2).2
          have hcast : (((i_seq n.1 hn).val - j.val : ℕ) : ℝ) =
              ((i_seq n.1 hn).val : ℝ) - (j.val : ℝ) := Nat.cast_sub hgt.le
          have hle : (i_seq n.1 hn).val - j.val ≤ 1 := by exact_mod_cast (hcast ▸ h1)
          omega
        have hi_pos : 0 < (i_seq n.1 hn).val := by omega
        have hj_fin : j = ⟨(i_seq n.1 hn).val - 1, by have := (i_seq n.1 hn).isLt; omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hs_pos :=
          interSpacing_pos_of_mem_lineDomain hL (hdom n.1 hn t ht) (i_seq n.1 hn) hi_pos
        have hs_le := hs_bd n.1 hn (i_seq n.1 hn) hi_pos
        have hsub : x_seq n.1 t (i_seq n.1 hn) - x_seq n.1 t j =
            -interSpacing (x_seq n.1 t) (i_seq n.1 hn) hi_pos := by simp [hj_fin]
        rw [hsub, abs_neg, abs_of_pos hs_pos, le_div_iff₀ hn_pos, mul_comm]
        exact hs_le.trans (le_max_left _ _)
    have hdiv : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ max M_s 0 / (n.1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_subtype3_cast_atTop
    have hneg : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ -(max M_s 0 / (n.1 : ℝ))) atTop (𝓝 0) := by
      simpa using hdiv.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hdiv
      (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).1)
      (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).2)
  refine ⟨j_seq, ?_⟩
  have heq : (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (j_seq n.1 n.2).1) =
      fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2) -
        (x_seq n.1 t (i_seq n.1 n.2) - x_seq n.1 t (j_seq n.1 n.2).1) :=
    by ext n; ring
  rw [heq]; simpa using hi_tend.sub hj_diff

/-- Passage to the limit `n → ∞` yielding `SatisfiesContinuityPDE ρ v I` (`\eqref{A.10}` to
`\eqref{GrindEQ__4_3_}`). -/
theorem tendsto_continuityPDE_of_interp {m L vMax : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    {x_seq v_seq : (n : ℕ) → ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ} {I U : ℝ → Set ℝ}
    (hdom : ∀ n ≥ 3, ∀ t > 0, (x_seq n t, v_seq n t) ∈ lineDomain n L vMax)
    (hx_der : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, HasDerivAt (fun τ ↦ x_seq n τ i) (v_seq n t i) t)
    (hρ_interp : ∀ n ≥ 3, ∀ t > 0, ∀ (i : Fin n) (hi : 0 < i.val),
      ρ t (x_seq n t i) = m / ((n : ℝ) * interSpacing (x_seq n t) i hi))
    (hv_interp : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, v t (x_seq n t i) = v_seq n t i)
    (hU_open : ∀ t > 0, IsOpen (U t))
    (hU_sub : ∀ n ≥ 3, ∀ t > 0, ∀ i : Fin n, x_seq n t i ∈ U t)
    (hU_conv : ∀ t > 0, Convex ℝ (U t))
    (hI_sub : ∀ t > 0, I t ⊆ U t)
    (hρ_diff_t : ∀ t > 0, ∀ x ∈ U t, DifferentiableAt ℝ (Function.uncurry ρ) (t, x))
    (hρ_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (ρ t) (U t))
    (hρ_cont_t : ∀ t > 0, ContinuousOn (fun x ↦ deriv (fun τ ↦ ρ τ x) t) (U t))
    (hv_reg_x : ∀ t > 0, ContDiffOn ℝ 2 (v t) (U t))
    (hs_bd : ∀ t > 0, ∃ M_s, ∀ n ≥ 3, ∀ (i : Fin n) (hi : 0 < i.val),
      (n : ℝ) * interSpacing (x_seq n t) i hi ≤ M_s)
    (hv2_bd : ∀ t > 0, ∃ M_v2 ≥ 0, ∀ x ∈ U t, |deriv (deriv (v t)) x| ≤ M_v2)
    (happrox : ∀ t > 0, ∀ x ∈ I t, ∃ i_seq : (n : ℕ) → 3 ≤ n → Fin n,
      Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ x_seq n.1 t (i_seq n.1 n.2)) atTop (𝓝 x)) :
    SatisfiesContinuityPDE ρ v I := by
  rw [satisfiesContinuityPDE_iff]
  intro t ht x hx
  obtain ⟨i_seq, hi_tend⟩ := happrox t ht x hx
  obtain ⟨M_s, hMs⟩ := hs_bd t ht
  obtain ⟨M_v2, hMv2, hMv2_bd⟩ := hv2_bd t ht
  obtain ⟨j_seq, hj_tend⟩ := tendsto_shifted_interior_seq hL hdom ht hMs hi_tend
  let x_eval : {n : ℕ // 3 ≤ n} → ℝ := fun n ↦ x_seq n.1 t (j_seq n.1 n.2).1
  let F : ℝ → ℝ := fun y ↦ deriv (fun τ ↦ ρ τ y) t + deriv (fun ξ ↦ ρ t ξ * v t ξ) y
  have hF_cont : ContinuousAt F x := by
    have h1 : ContinuousWithinAt (fun y ↦ deriv (fun τ ↦ ρ τ y) t) (U t) x :=
      hρ_cont_t t ht x (hI_sub t ht hx)
    have hprod_reg : ContDiffOn ℝ 1 (fun ξ ↦ ρ t ξ * v t ξ) (U t) :=
      ((hρ_reg_x t ht).of_le (by norm_num)).mul ((hv_reg_x t ht).of_le (by norm_num))
    have hd_prod : ContDiffOn ℝ 0 (deriv (fun ξ ↦ ρ t ξ * v t ξ)) (U t) :=
      hprod_reg.deriv_of_isOpen (hU_open t ht) (by norm_num)
    exact (h1.add (hd_prod.continuousOn x (hI_sub t ht hx))).continuousAt
      ((hU_open t ht).mem_nhds (hI_sub t ht hx))
  have hF_eval : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ F (x_eval n)) atTop (𝓝 (F x)) :=
    hF_cont.tendsto.comp hj_tend
  have hF_zero : Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ F (x_eval n)) atTop (𝓝 0) := by
    have hbd : ∀ n : {n : ℕ // 3 ≤ n},
        |F (x_eval n)| ≤ (m * M_v2 / 2) * (n.1 : ℝ) ^ (-1 : ℝ) := fun n ↦ by
      have hn := n.2
      let j := (j_seq n.1 hn).1
      have hjL : 0 < j.val := (j_seq n.1 hn).2.1
      let j_prev : Fin n.1 := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hj_add : x_seq n.1 t j + interSpacing (x_seq n.1 t) j hjL = x_seq n.1 t j_prev := by
        simp [j_prev]
      have hsub_seg :
          uIcc (x_seq n.1 t j) (x_seq n.1 t j + interSpacing (x_seq n.1 t) j hjL) ⊆ U t := by
        rw [hj_add, ← segment_eq_uIcc]
        exact (hU_conv t ht).segment_subset
          (hU_sub n.1 hn t ht j) (hU_sub n.1 hn t ht j_prev)
      have hρ_x : DifferentiableAt ℝ (ρ t) (x_seq n.1 t j) :=
        ((hρ_reg_x t ht).contDiffAt ((hU_open t ht).mem_nhds
          (hU_sub n.1 hn t ht j))).differentiableAt (by norm_num)
      exact interp_continuity_residual_bound hm hL hMv2 ht (hdom n.1 hn t ht) j hjL
        (hx_der n.1 hn t ht j_prev) (hx_der n.1 hn t ht j)
        (hρ_diff_t t ht _ (hU_sub n.1 hn t ht j))
        (fun τ hτ ↦ hρ_interp n.1 hn τ hτ j hjL)
        (hv_interp n.1 hn t ht j_prev) (hv_interp n.1 hn t ht j)
        (hU_open t ht) hsub_seg hρ_x (hv_reg_x t ht)
        fun r hr ↦ hMv2_bd r (hsub_seg hr)
    have hpow :
        Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ (m * M_v2 / 2) * (n.1 : ℝ) ^ (-1 : ℝ))
          atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_subtype3_cast_atTop).const_mul
        (m * M_v2 / 2)
    have hneg :
        Tendsto (fun n : {n : ℕ // 3 ≤ n} ↦ -((m * M_v2 / 2) * (n.1 : ℝ) ^ (-1 : ℝ)))
          atTop (𝓝 0) := by
      simpa using hpow.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hpow
      (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).1)
      (Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).2)
  exact tendsto_nhds_unique hF_eval hF_zero

end ContinuityLimit

end Papers.arxiv_2203_02788
