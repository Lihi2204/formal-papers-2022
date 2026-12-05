module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Ascher, Armin Schikorra,
   "Carnot-Caratheodory and Koranyi-Geodesics in the Heisenberg Group", arXiv:2211.04412v1,
   https://arxiv.org/abs/2211.04412v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Metric Space Preliminaries: Curves, Curve Length, Arzelà–Ascoli, and Compact Geodesics

This module formalizes Section 2 of Josh Ascher and Armin Schikorra,
*"Carnot-Carathéodory and Korányi-Geodesics in the Heisenberg Group"*, `arXiv:2211.04412v1`,
under standard Lean axioms.

Working in an arbitrary metric space `(X, d)` with curves represented as maps `γ : ℝ → X` read on
closed parameter intervals `Set.Icc a b`, we formalize interval partitions, polygonal sums, the
variational curve length functional, rectifiability, subinterval additivity and continuity of
arclength, invariance under homeomorphic reparametrizations, the sequential Arzelà–Ascoli theorem,
Lipschitz constant-speed reparametrization onto `[0, 1]`, lower semicontinuity of curve length
under pointwise convergence, and the existence of length-minimizing curves (geodesics) in compact
subsets. We also connect `curveELengthOn` to Mathlib's `eVariationOn` and connect connecting curves
and length spaces to `TauCeti.IsCurveJoining` and `TauCeti.IsLengthSpace`.

## Main declarations

* `Papers.arxiv_2211_04412.IsCurveOn` and `Papers.arxiv_2211_04412.IsCurveConnectingOn`:
  continuous curves on `[a, b]` and curves connecting `p` to `q`, bridged on `[0, 1]` to
  `TauCeti.IsCurveJoining` via `isCurveConnectingOn_zero_one_iff`.
* `Papers.arxiv_2211_04412.IntervalPartition`, `Papers.arxiv_2211_04412.partitionSum`, and
  `Papers.arxiv_2211_04412.partitionRealSum`: finite strictly increasing partitions of `[a, b]`
  and their polygonal length sums in `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2211_04412.curveELengthOn` and `Papers.arxiv_2211_04412.IsRectifiableOn`:
  supremum of polygonal sums over partitions of `[a, b]` and finiteness of curve length, bridged to
  `eVariationOn` and `BoundedVariationOn` via `curveELengthOn_eq_eVariationOn` and
  `isRectifiableOn_iff_boundedVariationOn`.
* `Papers.arxiv_2211_04412.rectifiable_subinterval_properties` and
  `Papers.arxiv_2211_04412.not_monotoneOn_curveELengthOn_right_of_id`: subinterval finiteness,
  additivity, continuity, monotonicity of `s ↦ L(γ|_{[a, s]})`, antitonicity of
  `s ↦ L(γ|_{[s, b]})`, and the counterexample to right-endpoint monotone increasing behavior.
* `Papers.arxiv_2211_04412.IsReparametrization`, `Papers.arxiv_2211_04412.IntervalReparam`,
  and `Papers.arxiv_2211_04412.reparametrization_preserves_curve_and_length`: homeomorphic
  orientation-preserving interval reparametrizations and invariance of curve length.
* `Papers.arxiv_2211_04412.arzela_ascoli_Icc` and
  `Papers.arxiv_2211_04412.equicontinuous_of_uniform_lipschitz`: sequential Arzelà–Ascoli on
  `[0, 1]` with values in a compact subset `E ⊆ X`.
* `Papers.arxiv_2211_04412.exists_lipschitz_reparametrization`: Lipschitz reparametrization of
  any rectifiable curve on `[a, b]` to `[0, 1]` with Lipschitz constant `L(γ)`.
* `Papers.arxiv_2211_04412.curveELengthOn_le_liminf`: lower semicontinuity of `curveELengthOn`
  under pointwise convergence on `[a, b]`.
* `Papers.arxiv_2211_04412.exists_shortestCurve_in_compact` and
  `Papers.arxiv_2211_04412.exists_shortestCurve_in_compact_of_ne`: existence of a shortest
  connecting curve inside a compact subset `E ⊆ X`.

## Source correspondence

* Section 2 opening prose (`\label{s:prelimmetric}`, lines 225–228): `IsCurveOn`,
  `IsCurveConnectingOn`.
* Definition 2.1 (`\label{def:partition}`, lines 231–236): `IntervalPartition`.
* Definition 2.2 (`\label{def:length}`, lines 240–246) and Equation (2.1) (`\label{eq:lengthab}`,
  lines 247–251): `partitionSum`, `partitionRealSum`, `curveELengthOn`, `IsRectifiableOn`,
  `edist_le_curveELengthOn`, `dist_le_toReal_curveELengthOn`.
* Lemma 2.3 (`\label{la:absolutecontinuity}`, lines 254–281): `curveELengthOn_lt_top_left`,
  `curveELengthOn_lt_top_right`, `curveELengthOn_add_curveELengthOn`,
  `toReal_curveELengthOn_left_sub`, `toReal_curveELengthOn_right_sub`,
  `continuousOn_toReal_curveELengthOn_left`, `monotoneOn_toReal_curveELengthOn_left`,
  `continuousOn_toReal_curveELengthOn_right`, `antitoneOn_toReal_curveELengthOn_right`,
  `rectifiable_subinterval_properties`.
* Definition 2.4 and Lemma 2.5 (`\label{la:reparamlength}`, lines 354–380): `IsReparametrization`,
  `IntervalReparam`, `reparametrization_preserves_curve_and_length`, `affineReparam`,
  `curveELengthOn_comp_affineReparam`.
* Theorem 2.6 (`\label{th:arzelaascoli}`, lines 390–405): `arzela_ascoli_Icc`,
  `equicontinuous_of_uniform_lipschitz`.
* Proposition 2.7 (`\label{pr:reparam}`, lines 409–417): `exists_lipschitz_reparametrization`.
* Proposition 2.8 (`\label{la:llowersem}`, lines 527–532): `curveELengthOn_le_liminf`.
* Theorem 2.9 (`\label{th:existencegeodesic:compact}`, lines 588–594):
  `exists_shortestCurve_in_compact`, `exists_shortestCurve_in_compact_of_ne`.

## Formalization notes

* In Lemma 2.3 (line 271), the statement groups both
  `s ↦ L(γ|_{[a, s]})` and `s ↦ L(γ|_{[s, b]})` together as "continuous monotone increasing maps"
  on `[a, b]`. As shown in the paper's own proof display on line 280,
  `L(γ|_{[s₁, b]}) - L(γ|_{[s₂, b]}) = L(γ|_{[s₁, s₂]}) ≥ 0` for `a ≤ s₁ < s₂ ≤ b`, so
  `s ↦ L(γ|_{[s, b]})` is continuous and monotone decreasing (`AntitoneOn`) rather than monotone
  increasing (`MonotoneOn`). We prove `AntitoneOn` in `antitoneOn_toReal_curveELengthOn_right` and
  record the concrete counterexample `γ = id` on `[0, 1]` in
  `not_monotoneOn_curveELengthOn_right_of_id`.
-/

public section

namespace Papers.arxiv_2211_04412

open Filter Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### Curves and Connecting Curves -/

section Curves

variable {X : Type*} [TopologicalSpace X]

/-- A map `γ : ℝ → X` represents a curve on `[a, b]` if `a ≤ b` and `γ` is continuous on
`Set.Icc a b`. -/
def IsCurveOn (γ : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ ContinuousOn γ (Icc a b)

/-- Definitional unfolding of `IsCurveOn`. -/
theorem isCurveOn_def (γ : ℝ → X) (a b : ℝ) :
    IsCurveOn γ a b = (a ≤ b ∧ ContinuousOn γ (Icc a b)) := by
  unfold IsCurveOn; rfl

/-- Characterization of `IsCurveOn` in terms of interval order and `ContinuousOn`. -/
@[simp, grind =]
theorem isCurveOn_iff {γ : ℝ → X} {a b : ℝ} :
    IsCurveOn γ a b ↔ a ≤ b ∧ ContinuousOn γ (Icc a b) :=
  Iff.rfl

/-- The parameter endpoints of a curve satisfy `a ≤ b`. -/
theorem IsCurveOn.le {γ : ℝ → X} {a b : ℝ} (hγ : IsCurveOn γ a b) : a ≤ b :=
  hγ.1

/-- A curve on `[a, b]` is continuous on `Set.Icc a b`. -/
theorem IsCurveOn.continuousOn {γ : ℝ → X} {a b : ℝ} (hγ : IsCurveOn γ a b) :
    ContinuousOn γ (Icc a b) :=
  hγ.2

/-- Any constant map is a curve on `[a, b]` whenever `a ≤ b`. -/
theorem isCurveOn_const (x : X) {a b : ℝ} (hab : a ≤ b) : IsCurveOn (fun _ ↦ x) a b :=
  ⟨hab, continuousOn_const⟩

/-- Restricting a curve on `[a, b]` to `[c, d] ⊆ [a, b]` (`c ≤ d`) yields a curve on `[c, d]`. -/
theorem IsCurveOn.subinterval {γ : ℝ → X} {a b c d : ℝ}
    (hγ : IsCurveOn γ a b) (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) : IsCurveOn γ c d :=
  ⟨hcd, hγ.2.mono (Icc_subset_Icc hac hdb)⟩

/-- Restricting a curve on `[a, b]` to `[a, s₀]` for `s₀ ∈ [a, b]` yields a curve on `[a, s₀]`. -/
theorem IsCurveOn.left_subinterval {γ : ℝ → X} {a b s₀ : ℝ}
    (hγ : IsCurveOn γ a b) (hs₀ : s₀ ∈ Icc a b) : IsCurveOn γ a s₀ :=
  hγ.subinterval le_rfl hs₀.1 hs₀.2

/-- Restricting a curve on `[a, b]` to `[s₀, b]` for `s₀ ∈ [a, b]` yields a curve on `[s₀, b]`. -/
theorem IsCurveOn.right_subinterval {γ : ℝ → X} {a b s₀ : ℝ}
    (hγ : IsCurveOn γ a b) (hs₀ : s₀ ∈ Icc a b) : IsCurveOn γ s₀ b :=
  hγ.subinterval hs₀.1 hs₀.2 le_rfl

/-- A map `γ : ℝ → X` is a curve on `[a, b]` connecting `p` to `q` if it is a curve on `[a, b]`
with `γ a = p` and `γ b = q`. -/
def IsCurveConnectingOn (γ : ℝ → X) (a b : ℝ) (p q : X) : Prop :=
  IsCurveOn γ a b ∧ γ a = p ∧ γ b = q

/-- Definitional unfolding of `IsCurveConnectingOn`. -/
theorem isCurveConnectingOn_def (γ : ℝ → X) (a b : ℝ) (p q : X) :
    IsCurveConnectingOn γ a b p q = (IsCurveOn γ a b ∧ γ a = p ∧ γ b = q) := by
  unfold IsCurveConnectingOn; rfl

/-- Characterization of `IsCurveConnectingOn`. -/
@[simp, grind =]
theorem isCurveConnectingOn_iff {γ : ℝ → X} {a b : ℝ} {p q : X} :
    IsCurveConnectingOn γ a b p q ↔ IsCurveOn γ a b ∧ γ a = p ∧ γ b = q :=
  Iff.rfl

/-- A connecting curve on `[a, b]` is in particular a curve on `[a, b]`. -/
theorem IsCurveConnectingOn.isCurveOn {γ : ℝ → X} {a b : ℝ} {p q : X}
    (hγ : IsCurveConnectingOn γ a b p q) : IsCurveOn γ a b :=
  hγ.1

/-- Any constant map is a curve on `[a, b]` (`a ≤ b`) connecting `x` to `x`. -/
theorem isCurveConnectingOn_const (x : X) {a b : ℝ} (hab : a ≤ b) :
    IsCurveConnectingOn (fun _ ↦ x) a b x x :=
  ⟨isCurveOn_const x hab, rfl, rfl⟩

/-- On the unit interval `[0, 1]`, `IsCurveConnectingOn γ 0 1 p q` is equivalent to
`TauCeti.IsCurveJoining γ p q`. -/
theorem isCurveConnectingOn_zero_one_iff {γ : ℝ → X} {p q : X} :
    IsCurveConnectingOn γ 0 1 p q ↔ TauCeti.IsCurveJoining γ p q :=
  ⟨fun ⟨⟨_, hcont⟩, h0, h1⟩ ↦ ⟨hcont, h0, h1⟩, fun ⟨hcont, h0, h1⟩ ↦ ⟨⟨zero_le_one, hcont⟩, h0, h1⟩⟩

/-- Converts `IsCurveConnectingOn γ 0 1 p q` to `TauCeti.IsCurveJoining γ p q`. -/
theorem IsCurveConnectingOn.toIsCurveJoining {γ : ℝ → X} {p q : X}
    (hγ : IsCurveConnectingOn γ 0 1 p q) : TauCeti.IsCurveJoining γ p q :=
  isCurveConnectingOn_zero_one_iff.mp hγ

/-- Converts `TauCeti.IsCurveJoining γ p q` to `IsCurveConnectingOn γ 0 1 p q`. -/
theorem isCurveConnectingOn_of_isCurveJoining {γ : ℝ → X} {p q : X}
    (hγ : TauCeti.IsCurveJoining γ p q) : IsCurveConnectingOn γ 0 1 p q :=
  isCurveConnectingOn_zero_one_iff.mpr hγ

end Curves

/-! ### Interval Partitions and Polygonal Sums -/

/-- A finite partition `a = x_0 < x_1 < ... < x_n = b` of a closed interval `[a, b]`.
When `a = b`, the unique partition has `size = 0` and `x_0 = a = b`; when `a < b`, every
partition has `size ≥ 1`. -/
structure IntervalPartition (a b : ℝ) where
  /-- The number `n` of subintervals in the partition. -/
  size : ℕ
  /-- The ordered partition points `x_0, x_1, ..., x_n`. -/
  pts : Fin (size + 1) → ℝ
  /-- The initial partition point equals `a`. -/
  pts_zero : pts 0 = a
  /-- The terminal partition point equals `b`. -/
  pts_last : pts (Fin.last size) = b
  /-- The partition points are strictly increasing. -/
  strictMono : StrictMono pts

/-- Every partition of `[a, b]` witnesses `a ≤ b`. -/
theorem IntervalPartition.le {a b : ℝ} (P : IntervalPartition a b) : a ≤ b :=
  P.pts_zero.symm.trans_le
    ((P.strictMono.monotone (Fin.zero_le (Fin.last P.size))).trans_eq P.pts_last)

/-- Every point of a partition of `[a, b]` lies in `Set.Icc a b`. -/
theorem IntervalPartition.pts_mem_Icc {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin (P.size + 1)) : P.pts i ∈ Icc a b :=
  ⟨P.pts_zero.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
    (P.strictMono.monotone (Fin.le_last i)).trans_eq P.pts_last⟩

/-- Consecutive points of a partition are strictly ordered: `x_i < x_{i+1}`. -/
theorem IntervalPartition.pts_castSucc_lt_pts_succ {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin P.size) : P.pts i.castSucc < P.pts i.succ :=
  P.strictMono Fin.castSucc_lt_succ

/-- Consecutive points of a partition satisfy `x_i ≤ x_{i+1}`. -/
theorem IntervalPartition.pts_castSucc_le_pts_succ {a b : ℝ} (P : IntervalPartition a b)
    (i : Fin P.size) : P.pts i.castSucc ≤ P.pts i.succ :=
  (P.pts_castSucc_lt_pts_succ i).le

/-- The singleton partition `{a}` of a degenerate interval `[a, a]`. -/
@[expose]
def IntervalPartition.single (a : ℝ) : IntervalPartition a a where
  size := 0
  pts := fun _ ↦ a
  pts_zero := by rfl
  pts_last := by rfl
  strictMono := by intro i j hij; omega

/-- The two-point partition `{a, b}` of a nondegenerate interval `[a, b]` with `a < b`. -/
@[expose]
def IntervalPartition.pair {a b : ℝ} (hab : a < b) : IntervalPartition a b where
  size := 1
  pts i := if i = 0 then a else b
  pts_zero := by simp
  pts_last := by simp [Fin.last]
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (lt_irrefl _ hij).elim
    · simpa using hab
    · exact (Nat.not_lt_zero _ hij).elim
    · exact (lt_irrefl _ hij).elim

/-- Canonical elementary partition of `[a, b]` whenever `a ≤ b` (`{a}` if `a = b`, and `{a, b}`
if `a < b`). -/
noncomputable def IntervalPartition.ofLe {a b : ℝ} (hab : a ≤ b) : IntervalPartition a b := by
  classical
  exact if h : a = b then h ▸ IntervalPartition.single a
    else IntervalPartition.pair (lt_of_le_of_ne hab h)

/-- Uniform partition of `[a, b]` (`a < b`) into `n ≥ 1` subintervals of equal width
`(b - a) / n`. -/
@[expose]
noncomputable def IntervalPartition.uniform {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 0 < n) :
    IntervalPartition a b where
  size := n
  pts i := a + ((i : ℕ) : ℝ) / (n : ℝ) * (b - a)
  pts_zero := by simp
  pts_last := by
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Fin.last, div_self hn']
  strictMono := by
    intro i j hij
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : ((i : ℕ) : ℝ) / (n : ℝ) < ((j : ℕ) : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
    linarith [mul_lt_mul_of_pos_right hdiv (sub_pos.mpr hab)]

/-- Each subinterval of `IntervalPartition.uniform` has exact width `(b - a) / n`. -/
theorem IntervalPartition.uniform_sub {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (IntervalPartition.uniform hab n hn).pts i.succ -
      (IntervalPartition.uniform hab n hn).pts i.castSucc = (b - a) / (n : ℝ) := by
  dsimp only [IntervalPartition.uniform]
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

private theorem fin_sum_succ_sub_castSucc (n : ℕ) (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ i : Fin n, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih (fun j ↦ f j.castSucc), Fin.castSucc_zero, Fin.succ_last]
    ring

/-- The subinterval widths of any partition of `[a, b]` telescope to `b - a`. -/
theorem IntervalPartition.sum_sub_eq {a b : ℝ} (P : IntervalPartition a b) :
    ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) = b - a := by
  rw [fin_sum_succ_sub_castSucc, P.pts_last, P.pts_zero]

/-- The absolute subinterval widths of any partition of `[a, b]` sum to `b - a`. -/
theorem IntervalPartition.sum_abs_sub_eq {a b : ℝ} (P : IntervalPartition a b) :
    ∑ i : Fin P.size, |P.pts i.succ - P.pts i.castSucc| = b - a := by
  have hcongr : ∑ i : Fin P.size, |P.pts i.succ - P.pts i.castSucc| =
      ∑ i : Fin P.size, (P.pts i.succ - P.pts i.castSucc) :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr (P.pts_castSucc_le_pts_succ i))
  rw [hcongr, P.sum_sub_eq]

/-- Extended-real polygonal length sum `∑_{i=1}^n edist (γ(t_i)) (γ(t_{i-1}))` of `γ` along an
interval partition `P` of `[a, b]`. -/
noncomputable def partitionSum {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin P.size, edist (γ (P.pts i.succ)) (γ (P.pts i.castSucc))

/-- Real polygonal length sum `∑_{i=1}^n dist (γ(t_i)) (γ(t_{i-1}))` of `γ` along an interval
partition `P` of `[a, b]`. -/
def partitionRealSum {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) : ℝ :=
  ∑ i : Fin P.size, dist (γ (P.pts i.succ)) (γ (P.pts i.castSucc))

/-- Every real polygonal length sum is nonnegative. -/
theorem partitionRealSum_nonneg {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) : 0 ≤ partitionRealSum γ P :=
  Finset.sum_nonneg fun _ _ ↦ dist_nonneg

/-- Coercing `partitionRealSum γ P` via `ENNReal.ofReal` recovers `partitionSum γ P`. -/
@[simp]
theorem ofReal_partitionRealSum {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) :
    ENNReal.ofReal (partitionRealSum γ P) = partitionSum γ P := by
  rw [partitionRealSum, partitionSum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
  exact Finset.sum_congr rfl fun _ _ ↦ (edist_dist _ _).symm

/-- Every polygonal sum in a pseudo-metric space is finite. -/
theorem partitionSum_ne_top {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) : partitionSum γ P ≠ ⊤ := by
  rw [← ofReal_partitionRealSum]; exact ENNReal.ofReal_ne_top

/-- Taking `.toReal` of `partitionSum γ P` recovers `partitionRealSum γ P`. -/
@[simp]
theorem toReal_partitionSum {X : Type*} [PseudoMetricSpace X] (γ : ℝ → X) {a b : ℝ}
    (P : IntervalPartition a b) : (partitionSum γ P).toReal = partitionRealSum γ P := by
  rw [← ofReal_partitionRealSum, ENNReal.toReal_ofReal (partitionRealSum_nonneg γ P)]

/-! ### Curve Length and Rectifiability -/

/-- Extended-real length `L(γ)` of a map `γ : ℝ → X` on `[a, b]`, defined as the supremum of
polygonal sums over all partitions of `[a, b]`. -/
noncomputable def curveELengthOn {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ P : IntervalPartition a b, partitionSum γ P

/-- Definitional unfolding of `curveELengthOn`. -/
theorem curveELengthOn_def {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (a b : ℝ) :
    curveELengthOn γ a b = ⨆ P : IntervalPartition a b, partitionSum γ P := by
  unfold curveELengthOn; rfl

/-- Every polygonal sum along a partition `P` of `[a, b]` is bounded above by
`curveELengthOn γ a b`. -/
theorem partitionSum_le_curveELengthOn {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a b : ℝ} (P : IntervalPartition a b) : partitionSum γ P ≤ curveELengthOn γ a b :=
  le_iSup (partitionSum γ) P

/-- On any closed interval `[a, b]` with `a ≤ b`, `curveELengthOn γ a b` coincides with Mathlib's
total variation `eVariationOn γ (Set.Icc a b)`. -/
theorem curveELengthOn_eq_eVariationOn {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    curveELengthOn γ a b = eVariationOn γ (Icc a b) := by
  classical
  apply le_antisymm
  · refine iSup_le fun P ↦ ?_
    let u : ℕ → ℝ := fun k ↦ if hk : k < P.size + 1 then P.pts ⟨k, hk⟩ else b
    have hu_mono : MonotoneOn u (Iic P.size) := by
      intro i hi j hj hij
      have hi' : i < P.size + 1 := Nat.lt_succ_of_le hi
      have hj' : j < P.size + 1 := Nat.lt_succ_of_le hj
      simp only [u, dite_eq_left hi', dite_eq_left hj']
      exact P.strictMono.monotone hij
    have hu_mem : ∀ i ≤ P.size, u i ∈ Icc a b := by
      intro i hi
      have hi' : i < P.size + 1 := Nat.lt_succ_of_le hi
      simp only [u, dite_eq_left hi']
      exact P.pts_mem_Icc ⟨i, hi'⟩
    have hsum : partitionSum γ P =
        ∑ k ∈ Finset.range P.size, edist (γ (u (k + 1))) (γ (u k)) := by
      rw [partitionSum, ← Fin.sum_univ_eq_sum_range (fun k ↦ edist (γ (u (k + 1))) (γ (u k)))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : (i : ℕ) < P.size + 1 := Nat.lt_succ_of_lt i.2
      have hi2 : (i : ℕ) + 1 < P.size + 1 := Nat.add_lt_add_right i.2 1
      simp only [u, dite_eq_left hi1, dite_eq_left hi2]
      rfl
    rw [hsum]
    exact eVariationOn.sum_le_of_monotoneOn_Iic hu_mono hu_mem
  · rw [eVariationOn.eq_iSup_finset]
    refine iSup_le fun ⟨p, hp⟩ ↦ ?_
    let q : Finset ℝ := insert a (insert b p)
    have hpq : (p : Set ℝ) ⊆ (q : Set ℝ) := fun x hx ↦
      Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    have hq_sub : (q : Set ℝ) ⊆ Icc a b := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact left_mem_Icc.mpr hab
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact right_mem_Icc.mpr hab
        · exact hp hx''
    have ha_mem : a ∈ q := Finset.mem_insert_self a _
    have hb_mem : b ∈ q := Finset.mem_insert_of_mem (Finset.mem_insert_self b p)
    have hq_pos : 0 < q.card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    let m : ℕ := q.card - 1
    have hq_card : q.card = m + 1 := (Nat.sub_add_cancel hq_pos).symm
    let emb := q.orderEmbOfFin hq_card
    have hpts0 : emb 0 = a := by
      apply le_antisymm
      · have ha_range : a ∈ range emb := by rw [Finset.range_orderEmbOfFin q hq_card]; exact ha_mem
        rcases ha_range with ⟨i, hi⟩
        exact hi ▸ emb.monotone (Fin.zero_le i)
      · exact (hq_sub (Finset.orderEmbOfFin_mem q hq_card 0)).1
    have hptslast : emb (Fin.last m) = b := by
      apply le_antisymm
      · exact (hq_sub (Finset.orderEmbOfFin_mem q hq_card (Fin.last m))).2
      · have hb_range : b ∈ range emb := by rw [Finset.range_orderEmbOfFin q hq_card]; exact hb_mem
        rcases hb_range with ⟨i, hi⟩
        exact hi ▸ emb.monotone (Fin.le_last i)
    let P : IntervalPartition a b :=
      { size := m, pts := emb, pts_zero := hpts0, pts_last := hptslast,
        strictMono := emb.strictMono }
    let u : ℕ → ℝ := fun k ↦ P.pts ⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩
    have hu_mono : Monotone u := fun i j hij ↦
      P.strictMono.monotone (show min i m ≤ min j m by omega)
    have hu_img : (q : Set ℝ) = u '' Iic m := by
      ext x
      simp only [← Finset.range_orderEmbOfFin q hq_card, mem_range, mem_image, mem_Iic]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i.1 ≤ m := Nat.le_of_lt_succ i.2
        refine ⟨i.1, hi, ?_⟩
        simp only [u, P, Nat.min_eq_left hi, Fin.eta]
        rfl
      · rintro ⟨k, _, rfl⟩
        exact ⟨⟨min k m, Nat.lt_succ_of_le (Nat.min_le_right k m)⟩, rfl⟩
    have hvar_q : eVariationOn γ (q : Set ℝ) = partitionSum γ P := by
      rw [hu_img, eVariationOn.image_range_of_monotone γ hu_mono m, partitionSum,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ edist (γ (u k)) (γ (u (k + 1))))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : u ((i : ℕ) + 1) = P.pts i.succ := by
        simp only [u, P, Nat.min_eq_left i.2]; rfl
      have h2 : u (i : ℕ) = P.pts i.castSucc := by
        simp only [u, P, Nat.min_eq_left i.2.le]; rfl
      rw [edist_comm, h1, h2]
    exact (eVariationOn.mono γ hpq).trans (hvar_q.trans_le (partitionSum_le_curveELengthOn γ P))

/-- Order-agnostic bridge: `curveELengthOn γ a b = eVariationOn γ (Icc a b)` holds for all
`a b : ℝ` (both sides vanish when `b < a`). -/
theorem curveELengthOn_eq_eVariationOn' {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) : curveELengthOn γ a b = eVariationOn γ (Icc a b) := by
  rcases le_or_gt a b with hab | hba
  · exact curveELengthOn_eq_eVariationOn hab
  · have : IsEmpty (IntervalPartition a b) := ⟨fun P ↦ hba.not_ge P.le⟩
    rw [curveELengthOn, iSup_of_empty, Icc_eq_empty hba.not_ge,
      eVariationOn.subsingleton γ subsingleton_empty]
    rfl

/-- A curve `γ` is rectifiable on `[a, b]` if its length `curveELengthOn γ a b` is finite. -/
def IsRectifiableOn {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (a b : ℝ) : Prop :=
  curveELengthOn γ a b < ⊤

/-- Definitional unfolding of `IsRectifiableOn`. -/
theorem isRectifiableOn_def {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (a b : ℝ) :
    IsRectifiableOn γ a b = (curveELengthOn γ a b < ⊤) := by
  unfold IsRectifiableOn; rfl

/-- Characterization of `IsRectifiableOn`. -/
@[simp, grind =]
theorem isRectifiableOn_iff {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X} {a b : ℝ} :
    IsRectifiableOn γ a b ↔ curveELengthOn γ a b < ⊤ :=
  Iff.rfl

/-- On `[a, b]` with `a ≤ b`, `IsRectifiableOn γ a b` is equivalent to
`BoundedVariationOn γ (Icc a b)`. -/
theorem isRectifiableOn_iff_boundedVariationOn {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) :
    IsRectifiableOn γ a b ↔ BoundedVariationOn γ (Icc a b) := by
  rw [isRectifiableOn_iff, curveELengthOn_eq_eVariationOn hab, BoundedVariationOn,
    lt_top_iff_ne_top]

/-- Endpoint distance bound in extended reals: for `a ≤ b`, the distance between `γ a` and `γ b`
never exceeds `curveELengthOn γ a b`. -/
theorem edist_le_curveELengthOn {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a b : ℝ} (hab : a ≤ b) : edist (γ a) (γ b) ≤ curveELengthOn γ a b := by
  rw [curveELengthOn_eq_eVariationOn hab]
  exact eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- Endpoint distance bound in real numbers for rectifiable curves: if `a ≤ b` and
`curveELengthOn γ a b < ⊤`, then `dist (γ a) (γ b) ≤ (curveELengthOn γ a b).toReal`. -/
theorem dist_le_toReal_curveELengthOn {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hab : a ≤ b) (hfin : curveELengthOn γ a b < ⊤) :
    dist (γ a) (γ b) ≤ (curveELengthOn γ a b).toReal := by
  have hbv : BoundedVariationOn γ (Icc a b) := (isRectifiableOn_iff_boundedVariationOn hab).mp hfin
  rw [curveELengthOn_eq_eVariationOn hab]
  exact hbv.dist_le (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- For a rectifiable curve on `[a, b]` (`a ≤ b`), `(curveELengthOn γ a b).toReal` equals the real
supremum of `partitionRealSum γ P` over all partitions `P` of `[a, b]`. -/
theorem toReal_curveELengthOn_eq_iSup_partitionRealSum {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b) (hfin : curveELengthOn γ a b < ⊤) :
    (curveELengthOn γ a b).toReal = ⨆ P : IntervalPartition a b, partitionRealSum γ P := by
  let P₀ : IntervalPartition a b := IntervalPartition.ofLe hab
  have : Nonempty (IntervalPartition a b) := ⟨P₀⟩
  have hbdd : BddAbove (range (partitionRealSum γ : IntervalPartition a b → ℝ)) := by
    refine ⟨(curveELengthOn γ a b).toReal, ?_⟩
    rintro _ ⟨P, rfl⟩
    rw [← toReal_partitionSum]
    exact ENNReal.toReal_mono hfin.ne (partitionSum_le_curveELengthOn γ P)
  apply le_antisymm
  · have h0 : 0 ≤ ⨆ P : IntervalPartition a b, partitionRealSum γ P :=
      (partitionRealSum_nonneg γ P₀).trans (le_ciSup hbdd P₀)
    have hle : curveELengthOn γ a b ≤
        ENNReal.ofReal (⨆ P : IntervalPartition a b, partitionRealSum γ P) := by
      refine iSup_le fun P ↦ ?_
      rw [← ofReal_partitionRealSum]
      exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd P)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal h0)
  · refine ciSup_le fun P ↦ ?_
    rw [← toReal_partitionSum]
    exact ENNReal.toReal_mono hfin.ne (partitionSum_le_curveELengthOn γ P)

/-- Any constant map has zero curve length on `[a, b]`. -/
@[simp]
theorem curveELengthOn_const {X : Type*} [PseudoEMetricSpace X] (x : X) (a b : ℝ) :
    curveELengthOn (fun _ ↦ x) a b = 0 := by
  rw [curveELengthOn_eq_eVariationOn', eVariationOn.eq_zero_iff]; simp

/-- On a singleton interval `[a, a]`, every map has zero curve length. -/
@[simp]
theorem curveELengthOn_self {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X) (a : ℝ) :
    curveELengthOn γ a a = 0 := by
  rw [curveELengthOn_eq_eVariationOn le_rfl, Icc_self]
  exact eVariationOn.subsingleton γ subsingleton_singleton

/-- The identity map `id : ℝ → ℝ` on `[a, b]` (`a ≤ b`) has curve length
`ENNReal.ofReal (b - a)`. -/
theorem curveELengthOn_id {a b : ℝ} (hab : a ≤ b) :
    curveELengthOn (id : ℝ → ℝ) a b = ENNReal.ofReal (b - a) := by
  have : Nonempty (IntervalPartition a b) := ⟨IntervalPartition.ofLe hab⟩
  have hP (P : IntervalPartition a b) : partitionSum (id : ℝ → ℝ) P = ENNReal.ofReal (b - a) := by
    rw [← ofReal_partitionRealSum]
    congr 1
    simp only [partitionRealSum, id_eq, Real.dist_eq]
    exact P.sum_abs_sub_eq
  simp only [curveELengthOn, hP, ciSup_const]

/-! ### Subinterval Finiteness, Additivity, Continuity, and Monotonicity -/

/-- Curve length is monotone under inclusion of parameter intervals `[c, d] ⊆ [a, b]` (`c ≤ d`). -/
theorem curveELengthOn_mono_Icc {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a b c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) :
    curveELengthOn γ c d ≤ curveELengthOn γ a b := by
  rw [curveELengthOn_eq_eVariationOn hcd,
    curveELengthOn_eq_eVariationOn (hac.trans (hcd.trans hdb))]
  exact eVariationOn.mono γ (Icc_subset_Icc hac hdb)

/-- If `γ` has finite length on `[a, b]`, then `γ` has finite length on `[a, s₀]` for every
`s₀ ∈ [a, b]`. -/
theorem curveELengthOn_lt_top_left {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X}
    {a b s₀ : ℝ} (hfin : curveELengthOn γ a b < ⊤) (hs₀ : s₀ ∈ Icc a b) :
    curveELengthOn γ a s₀ < ⊤ :=
  (curveELengthOn_mono_Icc γ le_rfl hs₀.1 hs₀.2).trans_lt hfin

/-- If `γ` has finite length on `[a, b]`, then `γ` has finite length on `[s₀, b]` for every
`s₀ ∈ [a, b]`. -/
theorem curveELengthOn_lt_top_right {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X}
    {a b s₀ : ℝ} (hfin : curveELengthOn γ a b < ⊤) (hs₀ : s₀ ∈ Icc a b) :
    curveELengthOn γ s₀ b < ⊤ :=
  (curveELengthOn_mono_Icc γ hs₀.1 hs₀.2 le_rfl).trans_lt hfin

/-- Additivity of extended-real curve length over adjacent intervals `[a, s]` and `[s, b]`. -/
theorem curveELengthOn_add_curveELengthOn {X : Type*} [PseudoEMetricSpace X] (γ : ℝ → X)
    {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    curveELengthOn γ a s + curveELengthOn γ s b = curveELengthOn γ a b := by
  rw [curveELengthOn_eq_eVariationOn has, curveELengthOn_eq_eVariationOn hsb,
    curveELengthOn_eq_eVariationOn (has.trans hsb)]
  simpa only [univ_inter] using eVariationOn.Icc_add_Icc γ (s := univ) has hsb (mem_univ s)

/-- Real subinterval difference identity from the left endpoint: for `a ≤ s₁ ≤ s₂ ≤ b` and finite
total length on `[a, b]`, `(curveELengthOn γ a s₂).toReal - (curveELengthOn γ a s₁).toReal` equals
`(curveELengthOn γ s₁ s₂).toReal`. -/
theorem toReal_curveELengthOn_left_sub {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b s₁ s₂ : ℝ} (hfin : curveELengthOn γ a b < ⊤)
    (has₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂b : s₂ ≤ b) :
    (curveELengthOn γ a s₂).toReal - (curveELengthOn γ a s₁).toReal =
      (curveELengthOn γ s₁ s₂).toReal := by
  have h1 : curveELengthOn γ a s₁ ≠ ⊤ :=
    ((curveELengthOn_mono_Icc γ le_rfl has₁ (hs₁₂.trans hs₂b)).trans_lt hfin).ne
  have h2 : curveELengthOn γ s₁ s₂ ≠ ⊤ :=
    ((curveELengthOn_mono_Icc γ has₁ hs₁₂ hs₂b).trans_lt hfin).ne
  rw [← curveELengthOn_add_curveELengthOn γ has₁ hs₁₂, ENNReal.toReal_add h1 h2,
    add_sub_cancel_left]

/-- Real subinterval difference identity from the right endpoint: for `a ≤ s₁ ≤ s₂ ≤ b` and finite
total length on `[a, b]`, `(curveELengthOn γ s₁ b).toReal - (curveELengthOn γ s₂ b).toReal` equals
`(curveELengthOn γ s₁ s₂).toReal`. -/
theorem toReal_curveELengthOn_right_sub {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b s₁ s₂ : ℝ} (hfin : curveELengthOn γ a b < ⊤)
    (has₁ : a ≤ s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂b : s₂ ≤ b) :
    (curveELengthOn γ s₁ b).toReal - (curveELengthOn γ s₂ b).toReal =
      (curveELengthOn γ s₁ s₂).toReal := by
  have h1 : curveELengthOn γ s₁ s₂ ≠ ⊤ :=
    ((curveELengthOn_mono_Icc γ has₁ hs₁₂ hs₂b).trans_lt hfin).ne
  have h2 : curveELengthOn γ s₂ b ≠ ⊤ :=
    ((curveELengthOn_mono_Icc γ (has₁.trans hs₁₂) hs₂b le_rfl).trans_lt hfin).ne
  rw [← curveELengthOn_add_curveELengthOn γ hs₁₂ hs₂b, ENNReal.toReal_add h1 h2,
    add_sub_cancel_right]

/-- For a curve of finite length on `[a, b]`, `s ↦ (curveELengthOn γ a s).toReal` is monotone
increasing (`MonotoneOn`) on `[a, b]`. -/
theorem monotoneOn_toReal_curveELengthOn_left {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hfin : curveELengthOn γ a b < ⊤) :
    MonotoneOn (fun s ↦ (curveELengthOn γ a s).toReal) (Icc a b) := fun _ hs₁ _ hs₂ hs₁₂ ↦
  ENNReal.toReal_mono (curveELengthOn_lt_top_left hfin hs₂).ne
    (curveELengthOn_mono_Icc γ le_rfl hs₁.1 hs₁₂)

/-- For a curve of finite length on `[a, b]`, `s ↦ (curveELengthOn γ s b).toReal` is monotone
decreasing (`AntitoneOn`) on `[a, b]`. -/
theorem antitoneOn_toReal_curveELengthOn_right {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hfin : curveELengthOn γ a b < ⊤) :
    AntitoneOn (fun s ↦ (curveELengthOn γ s b).toReal) (Icc a b) := fun _ hs₁ _ hs₂ hs₁₂ ↦
  ENNReal.toReal_mono (curveELengthOn_lt_top_right hfin hs₁).ne
    (curveELengthOn_mono_Icc γ hs₁₂ hs₂.2 le_rfl)

/-- For a continuous curve of finite length on `[a, b]`, `s ↦ (curveELengthOn γ a s).toReal` is
continuous on `[a, b]`. -/
theorem continuousOn_toReal_curveELengthOn_left {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hγ : IsCurveOn γ a b) (hfin : curveELengthOn γ a b < ⊤) :
    ContinuousOn (fun s ↦ (curveELengthOn γ a s).toReal) (Icc a b) := by
  have hbv : BoundedVariationOn γ (Icc a b) :=
    (isRectifiableOn_iff_boundedVariationOn hγ.1).mp hfin
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hγ.1
  have hcont_var : ContinuousOn (variationOnFromTo γ (Icc a b) a) (Icc a b) := fun s hs ↦
    (hbv.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff ha hs).mpr (hγ.2 s hs)
  refine hcont_var.congr fun s hs ↦ ?_
  rw [curveELengthOn_eq_eVariationOn hs.1, variationOnFromTo.eq_of_le _ _ hs.1,
    inter_eq_self_of_subset_right (Icc_subset_Icc_right hs.2)]

/-- For a continuous curve of finite length on `[a, b]`, `s ↦ (curveELengthOn γ s b).toReal` is
continuous on `[a, b]`. -/
theorem continuousOn_toReal_curveELengthOn_right {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hγ : IsCurveOn γ a b) (hfin : curveELengthOn γ a b < ⊤) :
    ContinuousOn (fun s ↦ (curveELengthOn γ s b).toReal) (Icc a b) :=
  (continuousOn_const.sub (continuousOn_toReal_curveELengthOn_left hγ hfin)).congr fun _ hs ↦
    (toReal_curveELengthOn_left_sub hfin hs.1 hs.2 le_rfl).symm

/-- Subinterval regularity of a rectifiable curve on `[a, b]`: for every `s₀ ∈ [a, b]`, the
restrictions to `[a, s₀]` and `[s₀, b]` are rectifiable curves; furthermore,
`s ↦ (curveELengthOn γ a s).toReal` is continuous and monotone increasing on `[a, b]`, while
`s ↦ (curveELengthOn γ s b).toReal` is continuous and monotone decreasing (`AntitoneOn`) on
`[a, b]`. -/
theorem rectifiable_subinterval_properties {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hγ : IsCurveOn γ a b) (hfin : curveELengthOn γ a b < ⊤) :
    (∀ s₀ ∈ Icc a b, IsCurveOn γ a s₀ ∧ IsCurveOn γ s₀ b ∧
      curveELengthOn γ a s₀ < ⊤ ∧ curveELengthOn γ s₀ b < ⊤) ∧
    ContinuousOn (fun s ↦ (curveELengthOn γ a s).toReal) (Icc a b) ∧
    MonotoneOn (fun s ↦ (curveELengthOn γ a s).toReal) (Icc a b) ∧
    ContinuousOn (fun s ↦ (curveELengthOn γ s b).toReal) (Icc a b) ∧
    AntitoneOn (fun s ↦ (curveELengthOn γ s b).toReal) (Icc a b) :=
  ⟨fun _ hs₀ ↦ ⟨hγ.left_subinterval hs₀, hγ.right_subinterval hs₀,
      curveELengthOn_lt_top_left hfin hs₀, curveELengthOn_lt_top_right hfin hs₀⟩,
    continuousOn_toReal_curveELengthOn_left hγ hfin,
    monotoneOn_toReal_curveELengthOn_left hfin,
    continuousOn_toReal_curveELengthOn_right hγ hfin,
    antitoneOn_toReal_curveELengthOn_right hfin⟩

/-- Counterexample on `X = ℝ`: the identity curve `id : ℝ → ℝ` on `[0, 1]` is a continuous curve
of finite length `1`, yet `s ↦ (curveELengthOn id s 1).toReal` is not monotone increasing on
`[0, 1]` (it equals `1` at `s = 0` and `0` at `s = 1`). -/
theorem not_monotoneOn_curveELengthOn_right_of_id :
    IsCurveOn (id : ℝ → ℝ) 0 1 ∧
    curveELengthOn (id : ℝ → ℝ) 0 1 < ⊤ ∧
    ¬ MonotoneOn (fun s ↦ (curveELengthOn (id : ℝ → ℝ) s 1).toReal) (Icc 0 1) := by
  refine ⟨⟨zero_le_one, continuousOn_id⟩, ?_, ?_⟩
  · rw [curveELengthOn_id zero_le_one]; exact ENNReal.ofReal_lt_top
  · intro hmono
    have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only at hle
    rw [curveELengthOn_id zero_le_one, curveELengthOn_self] at hle
    norm_num at hle

/-! ### Reparametrization Invariance -/

/-- A map `τ : ℝ → ℝ` is an orientation-preserving reparametrization from `[c, d]` onto `[a, b]`
if `a ≤ b`, `c ≤ d`, `τ` restricts to a homeomorphism between `Icc c d` and `Icc a b`, and
`τ c = a`, `τ d = b`. -/
def IsReparametrization (a b c d : ℝ) (τ : ℝ → ℝ) : Prop :=
  a ≤ b ∧ c ≤ d ∧ ContinuousOn τ (Icc c d) ∧ BijOn τ (Icc c d) (Icc a b) ∧
    ContinuousOn (Function.invFunOn τ (Icc c d)) (Icc a b) ∧ τ c = a ∧ τ d = b

/-- Definitional unfolding of `IsReparametrization`. -/
theorem isReparametrization_def (a b c d : ℝ) (τ : ℝ → ℝ) :
    IsReparametrization a b c d τ =
      (a ≤ b ∧ c ≤ d ∧ ContinuousOn τ (Icc c d) ∧ BijOn τ (Icc c d) (Icc a b) ∧
        ContinuousOn (Function.invFunOn τ (Icc c d)) (Icc a b) ∧ τ c = a ∧ τ d = b) := by
  unfold IsReparametrization; rfl

/-- Bundled orientation-preserving homeomorphism `[c, d] ≃ₜ [a, b]` sending `c` to `a` and `d`
to `b`. -/
structure IntervalReparam (a b c d : ℝ) where
  /-- The target interval satisfies `a ≤ b`. -/
  le_ab : a ≤ b
  /-- The source interval satisfies `c ≤ d`. -/
  le_cd : c ≤ d
  /-- The underlying homeomorphism `Icc c d ≃ₜ Icc a b`. -/
  homeomorph : Icc c d ≃ₜ Icc a b
  /-- The left endpoint `c` maps to `a`. -/
  map_left : (homeomorph ⟨c, left_mem_Icc.mpr le_cd⟩ : ℝ) = a
  /-- The right endpoint `d` maps to `b`. -/
  map_right : (homeomorph ⟨d, right_mem_Icc.mpr le_cd⟩ : ℝ) = b

/-- Every reparametrization `τ` from `[c, d]` to `[a, b]` is strictly increasing on `[c, d]`. -/
theorem IsReparametrization.strictMonoOn {a b c d : ℝ} {τ : ℝ → ℝ}
    (hτ : IsReparametrization a b c d τ) : StrictMonoOn τ (Icc c d) := by
  rcases hτ with ⟨hab, hcd, hcont, hbij, _, hτc, hτd⟩
  exact hcont.strictMonoOn_of_injOn_Icc hcd (by rw [hτc, hτd]; exact hab) hbij.injOn

/-- Every reparametrization `τ` from `[c, d]` to `[a, b]` is monotone increasing on `[c, d]`. -/
theorem IsReparametrization.monotoneOn {a b c d : ℝ} {τ : ℝ → ℝ}
    (hτ : IsReparametrization a b c d τ) : MonotoneOn τ (Icc c d) :=
  hτ.strictMonoOn.monotoneOn

/-- Every reparametrization `τ` from `[c, d]` to `[a, b]` maps `Icc c d` onto `Icc a b`. -/
theorem IsReparametrization.image_eq {a b c d : ℝ} {τ : ℝ → ℝ}
    (hτ : IsReparametrization a b c d τ) : τ '' Icc c d = Icc a b :=
  hτ.2.2.2.1.image_eq

private noncomputable def orderIsoOfBijOnIcc {a b c d : ℝ} {τ : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn τ (Icc c d))
    (hbij : BijOn τ (Icc c d) (Icc a b)) (hτc : τ c = a) (hτd : τ d = b) :
    Icc c d ≃o Icc a b := by
  have hstrict : StrictMonoOn τ (Icc c d) :=
    hcont.strictMonoOn_of_injOn_Icc hcd (by rw [hτc, hτd]; exact hab) hbij.injOn
  let S : Icc c d → Icc a b := fun t ↦ ⟨τ t.1, hbij.mapsTo t.2⟩
  have hS_strict : StrictMono S := fun t u htu ↦ hstrict t.2 u.2 htu
  have hS_surj : Function.Surjective S := fun u ↦ by
    obtain ⟨t, ht, htu⟩ := hbij.surjOn u.2
    exact ⟨⟨t, ht⟩, Subtype.ext htu⟩
  exact hS_strict.orderIsoOfSurjective S hS_surj

/-- Any continuous bijection `τ` from `[c, d]` onto `[a, b]` (`a ≤ b`, `c ≤ d`) with `τ c = a` and
`τ d = b` automatically has a continuous inverse on `[a, b]`, hence satisfies
`IsReparametrization a b c d τ`. -/
theorem IsReparametrization.of_continuousOn_bijOn {a b c d : ℝ} {τ : ℝ → ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hcont : ContinuousOn τ (Icc c d))
    (hbij : BijOn τ (Icc c d) (Icc a b)) (hτc : τ c = a) (hτd : τ d = b) :
    IsReparametrization a b c d τ := by
  let e := orderIsoOfBijOnIcc hab hcd hcont hbij hτc hτd
  have hinv_cont : ContinuousOn (Function.invFunOn τ (Icc c d)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcongr : (Icc a b).domRestrict (Function.invFunOn τ (Icc c d)) =
        Subtype.val ∘ e.toHomeomorph.symm := by
      ext u
      have hinv : τ (Function.invFunOn τ (Icc c d) u.1) = u.1 :=
        hbij.surjOn.rightInvOn_invFunOn u.2
      have hmem : Function.invFunOn τ (Icc c d) u.1 ∈ Icc c d :=
        hbij.surjOn.mapsTo_invFunOn u.2
      have he : τ (e.symm u : ℝ) = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
      exact hbij.injOn hmem (e.symm u).2 (hinv.trans he.symm)
    rw [hcongr]
    exact continuous_subtype_val.comp e.toHomeomorph.continuous_invFun
  exact ⟨hab, hcd, hcont, hbij, hinv_cont, hτc, hτd⟩

/-- Converts an `IsReparametrization` into a bundled `IntervalReparam`. -/
noncomputable def IsReparametrization.toIntervalReparam {a b c d : ℝ} {τ : ℝ → ℝ}
    (hτ : IsReparametrization a b c d τ) : IntervalReparam a b c d := by
  rcases hτ with ⟨hab, hcd, hcont, hbij, _, hτc, hτd⟩
  exact
    { le_ab := hab
      le_cd := hcd
      homeomorph := (orderIsoOfBijOnIcc hab hcd hcont hbij hτc hτd).toHomeomorph
      map_left := hτc
      map_right := hτd }

/-- Extending a bundled `IntervalReparam` outside `[c, d]` via `IccExtend` yields a map `ℝ → ℝ`
satisfying `IsReparametrization`. -/
theorem IntervalReparam.isReparametrization {a b c d : ℝ} (R : IntervalReparam a b c d) :
    IsReparametrization a b c d
      (IccExtend R.le_cd (fun t : Icc c d ↦ (R.homeomorph t : ℝ))) := by
  let τ : ℝ → ℝ := IccExtend R.le_cd (fun t : Icc c d ↦ (R.homeomorph t : ℝ))
  have hτ_eq : ∀ t (ht : t ∈ Icc c d), τ t = (R.homeomorph ⟨t, ht⟩ : ℝ) := fun t ht ↦
    IccExtend_of_mem R.le_cd _ ht
  have hcont : ContinuousOn τ (Icc c d) :=
    (continuous_subtype_val.comp R.homeomorph.continuous).Icc_extend'.continuousOn
  have hbij : BijOn τ (Icc c d) (Icc a b) := by
    refine ⟨fun t ht ↦ hτ_eq t ht ▸ (R.homeomorph ⟨t, ht⟩).2, fun t₁ ht₁ t₂ ht₂ h12 ↦ ?_,
      fun y hy ↦ ?_⟩
    · rw [hτ_eq t₁ ht₁, hτ_eq t₂ ht₂] at h12
      exact congrArg Subtype.val (R.homeomorph.injective (Subtype.ext h12))
    · let x := R.homeomorph.symm ⟨y, hy⟩
      exact ⟨x.1, x.2, (hτ_eq x.1 x.2).trans
        (congrArg Subtype.val (R.homeomorph.apply_symm_apply ⟨y, hy⟩))⟩
  exact IsReparametrization.of_continuousOn_bijOn R.le_ab R.le_cd hcont hbij
    ((hτ_eq c (left_mem_Icc.mpr R.le_cd)).trans R.map_left)
    ((hτ_eq d (right_mem_Icc.mpr R.le_cd)).trans R.map_right)

/-- Reparametrizing a curve `γ` on `[a, b]` by `τ : [c, d] → [a, b]` yields a curve `γ ∘ τ` on
`[c, d]`. -/
theorem IsCurveOn.comp_reparametrization {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {a b c d : ℝ} {τ : ℝ → ℝ}
    (hγ : IsCurveOn γ a b) (hτ : IsReparametrization a b c d τ) : IsCurveOn (γ ∘ τ) c d :=
  ⟨hτ.2.1, hγ.2.comp hτ.2.2.1 hτ.2.2.2.1.mapsTo⟩

/-- Invariance of curve length under reparametrization: for any map `γ : ℝ → X` and any
reparametrization `τ` from `[c, d]` onto `[a, b]`, `curveELengthOn (γ ∘ τ) c d` equals
`curveELengthOn γ a b`. -/
theorem curveELengthOn_comp_reparametrization {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) {a b c d : ℝ} {τ : ℝ → ℝ} (hτ : IsReparametrization a b c d τ) :
    curveELengthOn (γ ∘ τ) c d = curveELengthOn γ a b := by
  rw [curveELengthOn_eq_eVariationOn hτ.2.1, curveELengthOn_eq_eVariationOn hτ.1,
    eVariationOn.comp_eq_of_monotoneOn γ τ hτ.monotoneOn, hτ.image_eq]

/-- Reparametrizing a curve `γ` on `[a, b]` by `τ : [c, d] → [a, b]` produces a curve `γ ∘ τ` on
`[c, d]` with identical curve length. -/
theorem reparametrization_preserves_curve_and_length {X : Type*} [MetricSpace X]
    {γ : ℝ → X} {a b c d : ℝ} {τ : ℝ → ℝ}
    (hγ : IsCurveOn γ a b) (hτ : IsReparametrization a b c d τ) :
    IsCurveOn (γ ∘ τ) c d ∧ curveELengthOn (γ ∘ τ) c d = curveELengthOn γ a b :=
  ⟨hγ.comp_reparametrization hτ, curveELengthOn_comp_reparametrization γ hτ⟩

/-- Standard affine parametrization `t ↦ t * b + (1 - t) * a` mapping `[0, 1]` onto `[a, b]`. -/
def affineReparam (a b : ℝ) (t : ℝ) : ℝ :=
  t * b + (1 - t) * a

/-- Left endpoint value of `affineReparam`. -/
@[simp]
theorem affineReparam_zero (a b : ℝ) : affineReparam a b 0 = a := by simp [affineReparam]

/-- Right endpoint value of `affineReparam`. -/
@[simp]
theorem affineReparam_one (a b : ℝ) : affineReparam a b 1 = b := by simp [affineReparam]

private theorem continuous_affineReparam (a b : ℝ) : Continuous (affineReparam a b) := by
  unfold affineReparam; fun_prop

private theorem mapsTo_affineReparam {a b : ℝ} (hab : a ≤ b) :
    MapsTo (affineReparam a b) (Icc 0 1) (Icc a b) := by
  rintro t ⟨ht0, ht1⟩
  simp only [affineReparam, mem_Icc]
  constructor <;> nlinarith

/-- Inverse affine parametrization `s ↦ (s - a) / (b - a)` mapping `[a, b]` (`a < b`) onto
`[0, 1]`. -/
noncomputable def invAffineReparam (a b : ℝ) (s : ℝ) : ℝ :=
  (s - a) / (b - a)

/-- When `a < b`, `affineReparam a b` is a reparametrization from `[0, 1]` onto `[a, b]`. -/
theorem isReparametrization_affineReparam {a b : ℝ} (hab : a < b) :
    IsReparametrization a b 0 1 (affineReparam a b) := by
  have hinj : InjOn (affineReparam a b) (Icc 0 1) := by
    intro t₁ _ t₂ _ h12
    simp only [affineReparam] at h12
    exact mul_right_cancel₀ (sub_ne_zero.mpr hab.ne') (by linarith)
  have hsurj : SurjOn (affineReparam a b) (Icc 0 1) (Icc a b) := by
    intro y ⟨hy1, hy2⟩
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hy1) hba.le,
      (div_le_one hba).mpr (sub_le_sub_right hy2 a)⟩, ?_⟩
    simp only [affineReparam]; field_simp [hba.ne']; ring
  exact IsReparametrization.of_continuousOn_bijOn hab.le zero_le_one
    (continuous_affineReparam a b).continuousOn ⟨mapsTo_affineReparam hab.le, hinj, hsurj⟩
    (affineReparam_zero a b) (affineReparam_one a b)

/-- When `a < b`, `invAffineReparam a b` is a reparametrization from `[a, b]` onto `[0, 1]`. -/
theorem isReparametrization_invAffineReparam {a b : ℝ} (hab : a < b) :
    IsReparametrization 0 1 a b (invAffineReparam a b) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont : Continuous (invAffineReparam a b) := by unfold invAffineReparam; fun_prop
  have hmaps : MapsTo (invAffineReparam a b) (Icc a b) (Icc 0 1) := fun s ⟨hs1, hs2⟩ ↦
    ⟨div_nonneg (sub_nonneg.mpr hs1) hba.le, (div_le_one hba).mpr (sub_le_sub_right hs2 a)⟩
  have hinj : InjOn (invAffineReparam a b) (Icc a b) := by
    intro s₁ _ s₂ _ h12
    simp only [invAffineReparam, div_eq_div_iff hba.ne' hba.ne'] at h12
    linarith [mul_right_cancel₀ hba.ne' h12]
  have hsurj : SurjOn (invAffineReparam a b) (Icc a b) (Icc 0 1) := by
    intro t ht
    refine ⟨affineReparam a b t, mapsTo_affineReparam hab.le ht, ?_⟩
    simp only [invAffineReparam, affineReparam]; field_simp [hba.ne']; ring
  exact IsReparametrization.of_continuousOn_bijOn zero_le_one hab.le hcont.continuousOn
    ⟨hmaps, hinj, hsurj⟩ (by simp [invAffineReparam])
    (by simp [invAffineReparam, div_self hba.ne'])

/-- Composing any curve `γ` on `[a, b]` (`a ≤ b`, including the degenerate case `a = b`) with
`affineReparam a b` gives a curve on `[0, 1]` with the same curve length. -/
theorem curveELengthOn_comp_affineReparam {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    curveELengthOn (γ ∘ affineReparam a b) 0 1 = curveELengthOn γ a b := by
  have hmono : MonotoneOn (affineReparam a b) (Icc 0 1) := fun s _ t _ hst ↦ by
    simp only [affineReparam]; nlinarith
  have himg : affineReparam a b '' Icc 0 1 = Icc a b := by
    rw [(continuous_affineReparam a b).continuousOn.image_Icc_of_monotoneOn zero_le_one hmono,
      affineReparam_zero, affineReparam_one]
  rw [curveELengthOn_eq_eVariationOn zero_le_one, curveELengthOn_eq_eVariationOn hab,
    eVariationOn.comp_eq_of_monotoneOn γ (affineReparam a b) hmono, himg]

/-- Composing a connecting curve `γ` on `[a, b]` with `affineReparam a b` produces a connecting
curve on `[0, 1]`. -/
theorem IsCurveConnectingOn.comp_affineReparam {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} {a b : ℝ} {p q : X} (hγ : IsCurveConnectingOn γ a b p q) :
    IsCurveConnectingOn (γ ∘ affineReparam a b) 0 1 p q :=
  ⟨⟨zero_le_one, hγ.1.2.comp (continuous_affineReparam a b).continuousOn
      (mapsTo_affineReparam hγ.1.1)⟩,
    by simpa using hγ.2.1, by simpa using hγ.2.2⟩

/-! ### Sequential Arzelà–Ascoli Theorem -/

/-- Sequential Arzelà–Ascoli theorem on `[0, 1]`: if `E ⊆ X` is compact and `γ : ℕ → ℝ → X` is an
equicontinuous sequence of maps sending `[0, 1]` into `E`, then there exist a strictly increasing
index subsequence `φ : ℕ → ℕ` and a limit curve `γ_lim : ℝ → X` continuous on `[0, 1]` with values
in `E` such that `γ (φ i)` converges uniformly to `γ_lim` on `[0, 1]`. -/
theorem arzela_ascoli_Icc {X : Type*} [MetricSpace X] {E : Set X} (hE : IsCompact E)
    {γ : ℕ → ℝ → X} (hmaps : ∀ k, MapsTo (γ k) (Icc 0 1) E)
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - t| < δ → ∀ k, dist (γ k t) (γ k s) < ε) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → X),
      StrictMono φ ∧
      ContinuousOn γ_lim (Icc 0 1) ∧
      MapsTo γ_lim (Icc 0 1) E ∧
      TendstoUniformlyOn (fun i ↦ γ (φ i)) γ_lim atTop (Icc 0 1) ∧
      Tendsto (fun i ↦ sSup ((fun t ↦ dist (γ (φ i) t) (γ_lim t)) '' Icc 0 1)) atTop (𝓝 0) := by
  let I := Icc (0 : ℝ) 1
  have hcont_k (k : ℕ) : Continuous (fun x : I ↦ γ k x.1) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, h⟩ := hequi ε hε
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have hyx : |x.1 - y.1| < δ := by rwa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] at hy
    exact h x.1 x.2 y.1 y.2 hyx k
  let F : ℕ → (I →ᵇ X) := fun k ↦
    BoundedContinuousFunction.mkOfCompact ⟨fun x : I ↦ γ k x.1, hcont_k k⟩
  let A : Set (I →ᵇ X) := range F
  have hin_E : ∀ (f : I →ᵇ X) (x : I), f ∈ A → f x ∈ E := by
    rintro _ x ⟨k, rfl⟩; exact hmaps k x.2
  have hEqui : Equicontinuous ((↑) : A → I → X) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hequi ε hε
    refine ⟨Metric.ball x₀ (δ / 2), Metric.ball_mem_nhds x₀ (half_pos hδ), ?_⟩
    rintro y hy z hz ⟨_, ⟨k, rfl⟩⟩
    have hyz : |z.1 - y.1| < δ := by
      have hd : dist z y < δ :=
        calc dist z y ≤ dist z x₀ + dist x₀ y := dist_triangle z x₀ y
          _ = dist z x₀ + dist y x₀ := by rw [dist_comm x₀ y]
          _ < δ / 2 + δ / 2 := add_lt_add hz hy
          _ = δ := add_halves δ
      rwa [Subtype.dist_eq, Real.dist_eq] at hd
    simpa [F] using h z.1 z.2 y.1 y.2 hyz k
  have hcomp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli E hE A hin_E hEqui
  obtain ⟨g, _, φ, hφ_mono, hφ_tendsto⟩ :=
    hcomp.isSeqCompact fun k ↦ subset_closure (mem_range_self k)
  let γ_lim : ℝ → X := IccExtend zero_le_one g
  have hγ_eq : ∀ t (ht : t ∈ Icc (0 : ℝ) 1), γ_lim t = g ⟨t, ht⟩ := fun t ht ↦
    IccExtend_of_mem zero_le_one g ht
  have hγ_cont : ContinuousOn γ_lim (Icc 0 1) := g.continuous.Icc_extend'.continuousOn
  have hdist_tendsto : Tendsto (fun i ↦ dist (F (φ i)) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_tendsto
  have hpt_le : ∀ i t (ht : t ∈ Icc (0 : ℝ) 1),
      dist (γ (φ i) t) (γ_lim t) ≤ dist (F (φ i)) g := by
    intro i t ht
    rw [hγ_eq t ht]
    change dist ((F (φ i)) ⟨t, ht⟩) (g ⟨t, ht⟩) ≤ dist (F (φ i)) g
    exact BoundedContinuousFunction.dist_coe_le_dist (⟨t, ht⟩ : I)
  have hγ_unif : TendstoUniformlyOn (fun i ↦ γ (φ i)) γ_lim atTop (Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.mp hdist_tendsto).2 ε hε] with i hi t ht
    rw [dist_comm]
    exact (hpt_le i t ht).trans_lt hi
  have hγ_maps : MapsTo γ_lim (Icc 0 1) E := fun t ht ↦
    hE.isClosed.mem_of_tendsto (hγ_unif.tendsto_at ht)
      (Eventually.of_forall fun i ↦ hmaps (φ i) ht)
  have hγ_sup :
      Tendsto (fun i ↦ sSup ((fun t ↦ dist (γ (φ i) t) (γ_lim t)) '' Icc 0 1)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist_tendsto
      (fun i ↦ ?_) (fun i ↦ ?_)
    · have hbdd : BddAbove ((fun t ↦ dist (γ (φ i) t) (γ_lim t)) '' Icc 0 1) :=
        ⟨dist (F (φ i)) g, by rintro _ ⟨t, ht, rfl⟩; exact hpt_le i t ht⟩
      exact dist_nonneg.trans
        (le_csSup hbdd (mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)))
    · refine csSup_le ((nonempty_Icc.mpr zero_le_one).image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hpt_le i t ht
  exact ⟨φ, γ_lim, hφ_mono, hγ_cont, hγ_maps, hγ_unif, hγ_sup⟩

/-- Uniform Lipschitz continuity on `[0, 1]` implies uniform equicontinuity on `[0, 1]`. -/
theorem equicontinuous_of_uniform_lipschitz {X : Type*} [MetricSpace X]
    {γ : ℕ → ℝ → X} {Λ : ℝ}
    (hLip : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ k s) (γ k t) ≤ Λ * |s - t|) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |s - t| < δ → ∀ k, dist (γ k t) (γ k s) < ε := by
  intro ε hε
  rcases le_or_gt Λ 0 with hΛ | hΛ
  · refine ⟨1, one_pos, fun s hs t ht _ k ↦ ?_⟩
    exact ((hLip k t ht s hs).trans (mul_nonpos_of_nonpos_of_nonneg hΛ (abs_nonneg _))).trans_lt hε
  · refine ⟨ε / Λ, div_pos hε hΛ, fun s hs t ht hst k ↦ ?_⟩
    calc dist (γ k t) (γ k s) ≤ Λ * |t - s| := hLip k t ht s hs
      _ = Λ * |s - t| := by rw [abs_sub_comm]
      _ < Λ * (ε / Λ) := mul_lt_mul_of_pos_left hst hΛ
      _ = ε := mul_div_cancel₀ ε hΛ.ne'

/-! ### Monotone Lipschitz Reparametrization -/

/-- Monotone Lipschitz reparametrization onto `[0, 1]`: every continuous curve `γ` on `[a, b]` of
finite length admits a continuous curve `γ_tilde` on `[0, 1]` with the same endpoints, the same
image set, the same curve length, and Lipschitz constant `(curveELengthOn γ a b).toReal` on
`[0, 1]`. -/
theorem exists_lipschitz_reparametrization {X : Type*} [MetricSpace X] {γ : ℝ → X}
    {a b : ℝ} (hγ : IsCurveOn γ a b) (hfin : curveELengthOn γ a b < ⊤) :
    ∃ γ_tilde : ℝ → X,
      IsCurveOn γ_tilde 0 1 ∧
      γ_tilde 0 = γ a ∧
      γ_tilde 1 = γ b ∧
      γ_tilde '' Icc 0 1 = γ '' Icc a b ∧
      curveELengthOn γ_tilde 0 1 = curveELengthOn γ a b ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        dist (γ_tilde s) (γ_tilde t) ≤ (curveELengthOn γ a b).toReal * |s - t| := by
  have hab : a ≤ b := hγ.1
  have hcont : ContinuousOn γ (Icc a b) := hγ.2
  have hbv : BoundedVariationOn γ (Icc a b) :=
    (isRectifiableOn_iff_boundedVariationOn hab).mp hfin
  let L : ℝ := (eVariationOn γ (Icc a b)).toReal
  have hL_eq : (curveELengthOn γ a b).toReal = L := by rw [curveELengthOn_eq_eVariationOn hab]
  have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨g, hg_lip, hfactor, hg_var⟩ := hbv.exists_arclength_factorization hcont hab
  let φ : ℝ → ℝ := fun s ↦ L * s
  have hφ_cont : Continuous φ := continuous_const.mul continuous_id
  have hφ_mono : MonotoneOn φ (Icc 0 1) := fun s _ t _ hst ↦
    mul_le_mul_of_nonneg_left hst hL_nonneg
  have hφ_img : φ '' Icc 0 1 = Icc 0 L := by
    rw [hφ_cont.continuousOn.image_Icc_of_monotoneOn zero_le_one hφ_mono]; simp [φ]
  have hφ_maps : MapsTo φ (Icc 0 1) (Icc 0 L) := fun s hs ↦ hφ_img ▸ mem_image_of_mem φ hs
  refine ⟨g ∘ φ, ⟨zero_le_one, hg_lip.continuousOn.comp hφ_cont.continuousOn hφ_maps⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [φ, Function.comp_apply, variationOnFromTo.self] using hfactor (left_mem_Icc.mpr hab)
  · have hvar_ab : variationOnFromTo γ (Icc a b) a b = L := by
      rw [variationOnFromTo.eq_of_le _ _ hab, inter_self]
    simpa [φ, Function.comp_apply, hvar_ab] using hfactor (right_mem_Icc.mpr hab)
  · rw [image_comp, hφ_img, ← hbv.image_variationOnFromTo_Icc hcont hab, ← image_comp]
    exact hfactor.image_eq
  · rw [curveELengthOn_eq_eVariationOn zero_le_one, curveELengthOn_eq_eVariationOn hab,
      eVariationOn.comp_eq_of_monotoneOn g φ hφ_mono, hφ_img,
      hg_var 0 (left_mem_Icc.mpr hL_nonneg) L (right_mem_Icc.mpr hL_nonneg) hL_nonneg,
      sub_zero, ENNReal.ofReal_toReal hbv]
  · intro s hs t ht
    have hdist := hg_lip.dist_le_mul (φ s) (hφ_maps hs) (φ t) (hφ_maps ht)
    rw [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
    have hmul : |φ s - φ t| = L * |s - t| := by
      dsimp only [φ]; rw [← mul_sub, abs_mul, abs_of_nonneg hL_nonneg]
    rwa [hL_eq, ← hmul]

/-! ### Lower Semicontinuity of the Length Functional -/

/-- Lower semicontinuity of curve length under pointwise convergence: if `γ_seq n` converges
pointwise on `[a, b]` (`a ≤ b`) to `γ`, then `curveELengthOn γ a b` is at most
`liminf_{n → ∞} curveELengthOn (γ_seq n) a b`. -/
theorem curveELengthOn_le_liminf {X : Type*} [MetricSpace X]
    {γ_seq : ℕ → ℝ → X} {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hconv : ∀ t ∈ Icc a b, Tendsto (fun n ↦ γ_seq n t) atTop (𝓝 (γ t))) :
    curveELengthOn γ a b ≤ liminf (fun n ↦ curveELengthOn (γ_seq n) a b) atTop := by
  simp_rw [curveELengthOn_eq_eVariationOn hab]
  exact TauCeti.eVariationOn_le_liminf_of_eventually_le (Eventually.of_forall fun _ ↦ le_rfl) hconv

/-! ### Shortest Curves and Existence of Geodesics in Compact Sets -/

/-- A curve `γ` on `[a, b]` is a shortest curve (minimizing geodesic) from `p` to `q` in `X` if it
connects `p` to `q` and has length less than or equal to every curve connecting `p` to `q` on any
closed interval `[c, d]`. -/
def IsShortestCurveOn {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) (p q : X) : Prop :=
  IsCurveConnectingOn γ a b p q ∧
    ∀ ⦃c d : ℝ⦄ ⦃γ' : ℝ → X⦄, IsCurveConnectingOn γ' c d p q →
      curveELengthOn γ a b ≤ curveELengthOn γ' c d

/-- Definitional unfolding of `IsShortestCurveOn`. -/
theorem isShortestCurveOn_def {X : Type*} [PseudoEMetricSpace X]
    (γ : ℝ → X) (a b : ℝ) (p q : X) :
    IsShortestCurveOn γ a b p q =
      (IsCurveConnectingOn γ a b p q ∧
        ∀ ⦃c d : ℝ⦄ ⦃γ' : ℝ → X⦄, IsCurveConnectingOn γ' c d p q →
          curveELengthOn γ a b ≤ curveELengthOn γ' c d) := by
  unfold IsShortestCurveOn; rfl

/-- On `[0, 1]`, minimizing length among all curves on arbitrary intervals `[c, d]` is equivalent
to minimizing length among curves on `[0, 1]`. -/
theorem isShortestCurveOn_zero_one_iff {X : Type*} [PseudoEMetricSpace X]
    {γ : ℝ → X} {p q : X} :
    IsShortestCurveOn γ 0 1 p q ↔
      IsCurveConnectingOn γ 0 1 p q ∧
        ∀ ⦃γ' : ℝ → X⦄, IsCurveConnectingOn γ' 0 1 p q →
          curveELengthOn γ 0 1 ≤ curveELengthOn γ' 0 1 := by
  refine ⟨fun ⟨hconn, hmin⟩ ↦ ⟨hconn, fun γ' hγ' ↦ hmin hγ'⟩,
    fun ⟨hconn, hmin⟩ ↦ ⟨hconn, fun c d γ' hγ' ↦ ?_⟩⟩
  rw [← curveELengthOn_comp_affineReparam γ' hγ'.1.1]
  exact hmin hγ'.comp_affineReparam

/-- Characterization of `TauCeti.IsLengthSpace X` in terms of `IsCurveConnectingOn` and
`curveELengthOn`. -/
theorem isLengthSpace_iff_edist_eq_iInf_curveELengthOn {X : Type*} [PseudoEMetricSpace X] :
    TauCeti.IsLengthSpace X ↔
      ∀ p q : X,
        edist p q = ⨅ (γ : ℝ → X) (_ : IsCurveConnectingOn γ 0 1 p q), curveELengthOn γ 0 1 := by
  constructor
  · intro h p q
    rw [h.edist_eq_iInf p q]
    refine iInf_congr fun γ ↦ ?_
    rw [isCurveConnectingOn_zero_one_iff, curveELengthOn_eq_eVariationOn zero_le_one]
  · intro h
    refine ⟨fun p q ↦ ?_⟩
    rw [h p q]
    refine iInf_congr fun γ ↦ ?_
    rw [← isCurveConnectingOn_zero_one_iff, ← curveELengthOn_eq_eVariationOn zero_le_one]

/-- If there exist points `p, q : X` and a shortest curve `γ` on `[0, 1]` from `p` to `q` whose
length is strictly greater than `edist p q`, then `X` is not a length space. -/
theorem not_isLengthSpace_of_edist_lt_shortestCurve {X : Type*} [PseudoEMetricSpace X]
    {p q : X} {γ : ℝ → X} (hshort : IsShortestCurveOn γ 0 1 p q)
    (hlt : edist p q < curveELengthOn γ 0 1) : ¬ TauCeti.IsLengthSpace X := by
  intro hlen
  have heq := (isLengthSpace_iff_edist_eq_iInf_curveELengthOn.mp hlen) p q
  have hle : curveELengthOn γ 0 1 ≤
      ⨅ (γ' : ℝ → X) (_ : IsCurveConnectingOn γ' 0 1 p q), curveELengthOn γ' 0 1 :=
    le_iInf₂ fun γ' hγ' ↦ (isShortestCurveOn_zero_one_iff.mp hshort).2 hγ'
  exact (hlt.trans_le (hle.trans_eq heq.symm)).false

/-- Existence of shortest connecting curves (minimizing geodesics) inside a compact subset
`E ⊆ X`: if `E` is compact and `p, q` are connected in `E` by at least one curve `γ₀` of finite
length, then there exists a curve `γ` on `[0, 1]` with values in `E` connecting `p` to `q` that
attains the infimum of `curveELengthOn` over all continuous curves on `[0, 1]` in `E` connecting
`p` to `q`. -/
theorem exists_shortestCurve_in_compact {X : Type*} [MetricSpace X]
    {E : Set X} (hE : IsCompact E) {p q : X} {γ₀ : ℝ → X}
    (hγ₀ : IsCurveConnectingOn γ₀ 0 1 p q) (hE₀ : MapsTo γ₀ (Icc 0 1) E)
    (hfin₀ : curveELengthOn γ₀ 0 1 < ⊤) :
    ∃ γ : ℝ → X,
      IsCurveConnectingOn γ 0 1 p q ∧
      MapsTo γ (Icc 0 1) E ∧
      curveELengthOn γ 0 1 < ⊤ ∧
      curveELengthOn γ 0 1 =
        (⨅ (γ' : ℝ → X) (_ : IsCurveConnectingOn γ' 0 1 p q) (_ : MapsTo γ' (Icc 0 1) E),
          curveELengthOn γ' 0 1) ∧
      ∀ γ' : ℝ → X, IsCurveConnectingOn γ' 0 1 p q → MapsTo γ' (Icc 0 1) E →
        curveELengthOn γ 0 1 ≤ curveELengthOn γ' 0 1 := by
  let I_inf : ℝ≥0∞ :=
    ⨅ (γ' : ℝ → X) (_ : IsCurveConnectingOn γ' 0 1 p q) (_ : MapsTo γ' (Icc 0 1) E),
      curveELengthOn γ' 0 1
  have hI_lt_top : I_inf < ⊤ := (iInf₂_le_of_le γ₀ hγ₀ (iInf_le _ hE₀)).trans_lt hfin₀
  have hI_ne_top : I_inf ≠ ⊤ := hI_lt_top.ne
  have hex_min : ∀ k : ℕ, ∃ γ_k : ℝ → X,
      IsCurveConnectingOn γ_k 0 1 p q ∧
      MapsTo γ_k (Icc 0 1) E ∧
      curveELengthOn γ_k 0 1 < I_inf + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hlt : I_inf < I_inf + ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.lt_add_right hI_ne_top (ENNReal.ofReal_pos.mpr hk_pos).ne'
    simpa only [I_inf, iInf_lt_iff, exists_prop] using hlt
  choose γ₁ hconn₁ hmaps₁ hlen₁ using hex_min
  have hfin₁ (k : ℕ) : curveELengthOn (γ₁ k) 0 1 < ⊤ :=
    (hlen₁ k).trans (ENNReal.add_lt_top.mpr ⟨hI_lt_top, ENNReal.ofReal_lt_top⟩)
  choose γ₂ hcurve₂ h0₂ h1₂ himg₂ hlen₂ hlip₂ using fun k ↦
    exists_lipschitz_reparametrization (hconn₁ k).1 (hfin₁ k)
  have hmaps₂ (k : ℕ) : MapsTo (γ₂ k) (Icc 0 1) E := by
    rw [mapsTo_iff_image_subset, himg₂ k]
    exact mapsTo_iff_image_subset.mp (hmaps₁ k)
  have hconn₂ (k : ℕ) : IsCurveConnectingOn (γ₂ k) 0 1 p q :=
    ⟨hcurve₂ k, (h0₂ k).trans (hconn₁ k).2.1, (h1₂ k).trans (hconn₁ k).2.2⟩
  have hLip_unif : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ₂ k s) (γ₂ k t) ≤ (I_inf.toReal + 1) * |s - t| := by
    intro k s hs t ht
    have hk_le_one : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hbound : curveELengthOn (γ₁ k) 0 1 ≤ I_inf + 1 := by
      refine (hlen₁ k).le.trans ?_
      gcongr
      exact (ENNReal.ofReal_le_ofReal hk_le_one).trans_eq ENNReal.ofReal_one
    have hadd_ne_top : I_inf + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hI_ne_top, ENNReal.one_ne_top⟩
    have htoReal_le : (curveELengthOn (γ₁ k) 0 1).toReal ≤ I_inf.toReal + 1 := by
      have htr := ENNReal.toReal_mono hadd_ne_top hbound
      rwa [ENNReal.toReal_add hI_ne_top ENNReal.one_ne_top, ENNReal.toReal_one] at htr
    exact (hlip₂ k s hs t ht).trans (mul_le_mul_of_nonneg_right htoReal_le (abs_nonneg _))
  obtain ⟨φ, γ, hφ_mono, hγ_cont, hγ_maps, hγ_unif, _⟩ :=
    arzela_ascoli_Icc hE hmaps₂ (equicontinuous_of_uniform_lipschitz hLip_unif)
  have hγ0 : γ 0 = p := by
    have ht0 := hγ_unif.tendsto_at (left_mem_Icc.mpr zero_le_one)
    simp only [(hconn₂ _).2.1] at ht0
    exact (tendsto_const_nhds_iff.mp ht0).symm
  have hγ1 : γ 1 = q := by
    have ht1 := hγ_unif.tendsto_at (right_mem_Icc.mpr zero_le_one)
    simp only [(hconn₂ _).2.2] at ht1
    exact (tendsto_const_nhds_iff.mp ht1).symm
  have hγ_conn : IsCurveConnectingOn γ 0 1 p q := ⟨⟨zero_le_one, hγ_cont⟩, hγ0, hγ1⟩
  have hI_le_γ : I_inf ≤ curveELengthOn γ 0 1 := iInf₂_le_of_le γ hγ_conn (iInf_le _ hγ_maps)
  have htendsto_len : Tendsto (fun i ↦ curveELengthOn (γ₂ (φ i)) 0 1) atTop (𝓝 I_inf) := by
    let ψ : ℕ → ℕ := fun i ↦ φ i + 1
    have hψ_mono : StrictMono ψ := fun i j hij ↦ Nat.add_lt_add_right (hφ_mono hij) 1
    have hinv_tendsto : Tendsto (fun i ↦ (1 : ℝ) / ((φ i : ℝ) + 1)) atTop (𝓝 0) := by
      simpa [ψ, Function.comp_def, Nat.cast_add, Nat.cast_one] using
        (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hψ_mono.tendsto_atTop
    have hupper : Tendsto (fun i ↦ I_inf + ENNReal.ofReal (1 / ((φ i : ℝ) + 1)))
        atTop (𝓝 I_inf) := by
      simpa [ENNReal.ofReal_zero] using
        tendsto_const_nhds.add (ENNReal.tendsto_ofReal hinv_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun i ↦ iInf₂_le_of_le (γ₂ (φ i)) (hconn₂ (φ i)) (iInf_le _ (hmaps₂ (φ i))))
      (fun i ↦ ?_)
    rw [hlen₂ (φ i)]
    exact (hlen₁ (φ i)).le
  have hγ_le_I : curveELengthOn γ 0 1 ≤ I_inf := by
    have hliminf := curveELengthOn_le_liminf zero_le_one (fun t ht ↦ hγ_unif.tendsto_at ht)
    rwa [htendsto_len.liminf_eq] at hliminf
  have hγ_eq_I : curveELengthOn γ 0 1 = I_inf := le_antisymm hγ_le_I hI_le_γ
  refine ⟨γ, hγ_conn, hγ_maps, hγ_eq_I.trans_lt hI_lt_top, hγ_eq_I, fun γ' hconn' hmaps' ↦ ?_⟩
  rw [hγ_eq_I]
  exact iInf₂_le_of_le γ' hconn' (iInf_le _ hmaps')

/-- Existence of a nondegenerate shortest curve in a compact set `E ⊆ X` between distinct points
`p ≠ q`: in addition to attaining the infimum of curve lengths in `E`, the shortest curve has
strictly positive length. -/
theorem exists_shortestCurve_in_compact_of_ne {X : Type*} [MetricSpace X]
    {E : Set X} (hE : IsCompact E) {p q : X} (hpq : p ≠ q) {γ₀ : ℝ → X}
    (hγ₀ : IsCurveConnectingOn γ₀ 0 1 p q) (hE₀ : MapsTo γ₀ (Icc 0 1) E)
    (hfin₀ : curveELengthOn γ₀ 0 1 < ⊤) :
    ∃ γ : ℝ → X,
      IsCurveConnectingOn γ 0 1 p q ∧
      MapsTo γ (Icc 0 1) E ∧
      0 < curveELengthOn γ 0 1 ∧
      curveELengthOn γ 0 1 < ⊤ ∧
      curveELengthOn γ 0 1 =
        (⨅ (γ' : ℝ → X) (_ : IsCurveConnectingOn γ' 0 1 p q) (_ : MapsTo γ' (Icc 0 1) E),
          curveELengthOn γ' 0 1) ∧
      ∀ γ' : ℝ → X, IsCurveConnectingOn γ' 0 1 p q → MapsTo γ' (Icc 0 1) E →
        curveELengthOn γ 0 1 ≤ curveELengthOn γ' 0 1 := by
  obtain ⟨γ, hconn, hmaps, hfin, heq, hmin⟩ :=
    exists_shortestCurve_in_compact hE hγ₀ hE₀ hfin₀
  have hpos : 0 < curveELengthOn γ 0 1 := by
    have hed : 0 < edist p q := edist_pos.mpr hpq
    rw [← hconn.2.1, ← hconn.2.2] at hed
    exact hed.trans_le (edist_le_curveELengthOn γ zero_le_one)
  exact ⟨γ, hconn, hmaps, hpos, hfin, heq, hmin⟩

end Papers.arxiv_2211_04412

end
