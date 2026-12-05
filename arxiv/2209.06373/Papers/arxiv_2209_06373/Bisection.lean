module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Si Chen, Junfeng Fan, "SEEK: model
   extraction attack against hybrid secure inference protocols", arXiv:2209.06373,
   https://arxiv.org/abs/2209.06373. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2209_06373.Defs

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Bisection Search (`search_critical`, Algorithm 1) (`arXiv:2209.06373`)

Formalization of Algorithm 1 (`\label{bisection}`, `search_critical`, `main.tex:205, 272-301`)
of Si Chen and Junfeng Fan, *SEEK: model extraction attack against hybrid secure inference
protocols* (`arXiv:2209.06373`), proved under standard Lean axioms.

## Main definitions

- `sphereMid`: normalized spherical midpoint `d • (u + w) / ‖u + w‖` (`main.tex:290`).
- `BisectState`, `bisectStep`, `bisectIter`: state and iteration of Algorithm 1
  (`main.tex:289-300`).

## Main results

- `norm_sphereMid`, `sphereMid_add_left_ne_zero`, `sphereMid_add_right_ne_zero`: norm and
  non-antipodality preservation of spherical bisection.
- `norm_sub_sphereMid_sq`, `norm_sub_sphereMid_sq_le`: exact chord-length contraction identity
  `‖u - m‖² = (d / (2 d + ‖u + w‖)) * ‖u - w‖² ≤ (1 / 2) * ‖u - w‖²`.
- `bisectIter_invariant`, `bisectIter_chord_le_eps`: loop invariants and explicit query-complexity
  termination bound `4 d² ≤ 2^k ε² → ‖w_k - u_k‖ ≤ ε`.
- `bisectIter_converges_to_weak_critical`: full Cauchy convergence to a sphere point `p*` on the
  decision boundary (`IsWeakCriticalLogits (F p*) c₁ c₂`).
- `HybridNet.search_critical_converges_deltaY`, `HybridNet.search_critical_converges_deltaZ`:
  specialization of Algorithm 1 to shifting `δy_ℓ` (Algorithm 1) and `δz_ℓ` (Algorithm 3).
- `antipodal_midpoint_zero`, `constant_classifier_no_critical_point`: sharp boundary witnesses
  for the non-antipodality (`main.tex:290`) and reachability (`main.tex:205`) conditions.
-/

public section

namespace Papers.arxiv_2209_06373

open Filter Topology
open scoped RealInnerProductSpace

section SphereGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalized spherical midpoint of `u` and `w` on the sphere of radius `d` (`main.tex:290`):
`m = (d / ‖u + w‖) • (u + w)`. -/
noncomputable def sphereMid (d : ℝ) (u w : E) : E :=
  (d / ‖u + w‖) • (u + w)

/-- Normalizing `(u + w) / 2` to radius `d` (as written in Algorithm 1 line 290) coincides with
`sphereMid d u w`. -/
theorem sphereMid_eq_half_normalized (d : ℝ) (u w : E) :
    (d / ‖((1 / 2 : ℝ) • (u + w))‖) • ((1 / 2 : ℝ) • (u + w)) = sphereMid d u w := by
  by_cases h : u + w = 0
  · simp [sphereMid, h]
  · have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr h
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), smul_smul, sphereMid]
    congr 1
    field_simp [ne_of_gt hpos]

/-- `sphereMid d u w` lies on the sphere of radius `d` whenever `0 ≤ d` and `u + w ≠ 0`. -/
theorem norm_sphereMid {d : ℝ} (hd : 0 ≤ d) {u w : E} (hne : u + w ≠ 0) :
    ‖sphereMid d u w‖ = d := by
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  rw [sphereMid, norm_smul, Real.norm_of_nonneg (div_nonneg hd (le_of_lt hpos))]
  field_simp [ne_of_gt hpos]

/-- Exact inner product of `u` with `sphereMid d u w` when `‖u‖ = ‖w‖ = d`. -/
theorem inner_left_sphereMid {d : ℝ} {u w : E} (hu : ‖u‖ = d) (hw : ‖w‖ = d)
    (hne : u + w ≠ 0) :
    ⟪u, sphereMid d u w⟫ = d * ‖u + w‖ / 2 := by
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  have hsum : ‖u + w‖ ^ 2 = 2 * d ^ 2 + 2 * ⟪u, w⟫ := by
    rw [norm_add_sq_real, hu, hw]; ring
  have hiuw : d ^ 2 + ⟪u, w⟫ = ‖u + w‖ ^ 2 / 2 := by linarith
  rw [sphereMid, inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hu, hiuw]
  field_simp [ne_of_gt hpos]

/-- Exact inner product of `w` with `sphereMid d u w` when `‖u‖ = ‖w‖ = d`. -/
theorem inner_right_sphereMid {d : ℝ} {u w : E} (hu : ‖u‖ = d) (hw : ‖w‖ = d)
    (hne : u + w ≠ 0) :
    ⟪w, sphereMid d u w⟫ = d * ‖u + w‖ / 2 := by
  have hcomm : sphereMid d u w = sphereMid d w u := by simp only [sphereMid, add_comm]
  rw [hcomm, inner_left_sphereMid hw hu (by rwa [add_comm]), add_comm]

/-- Non-antipodality is automatically preserved on the left sub-arc: `u + sphereMid d u w ≠ 0`. -/
theorem sphereMid_add_left_ne_zero {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    u + sphereMid d u w ≠ 0 := by
  intro h0
  have hsq : ‖u + sphereMid d u w‖ ^ 2 = 0 := by rw [h0, norm_zero]; norm_num
  rw [norm_add_sq_real, hu, norm_sphereMid (le_of_lt hd) hne,
    inner_left_sphereMid hu hw hne] at hsq
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  nlinarith

/-- Non-antipodality is automatically preserved on the right sub-arc: `sphereMid d u w + w ≠ 0`. -/
theorem sphereMid_add_right_ne_zero {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    sphereMid d u w + w ≠ 0 := by
  rw [add_comm]
  have hcomm : sphereMid d u w = sphereMid d w u := by simp only [sphereMid, add_comm]
  rw [hcomm]
  exact sphereMid_add_left_ne_zero hd hw hu (by rwa [add_comm])

/-- Exact spherical chord-length contraction identity for the left sub-arc. -/
theorem norm_sub_sphereMid_sq {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    ‖u - sphereMid d u w‖ ^ 2 = (d / (2 * d + ‖u + w‖)) * ‖u - w‖ ^ 2 := by
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  have hden : 0 < 2 * d + ‖u + w‖ := by linarith
  have hpar : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 4 * d ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, hu, hw]; ring
  have hleft : ‖u - sphereMid d u w‖ ^ 2 = 2 * d ^ 2 - d * ‖u + w‖ := by
    rw [norm_sub_sq_real, hu, norm_sphereMid (le_of_lt hd) hne,
      inner_left_sphereMid hu hw hne]
    ring
  rw [hleft]
  have hmul : (2 * d ^ 2 - d * ‖u + w‖) * (2 * d + ‖u + w‖) = d * ‖u - w‖ ^ 2 := by
    have : ‖u - w‖ ^ 2 = 4 * d ^ 2 - ‖u + w‖ ^ 2 := by linarith
    rw [this]; ring
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hden)]
  exact hmul

/-- Exact spherical chord-length contraction identity for the right sub-arc. -/
theorem norm_sphereMid_sub_sq {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    ‖sphereMid d u w - w‖ ^ 2 = (d / (2 * d + ‖u + w‖)) * ‖u - w‖ ^ 2 := by
  have hcomm : sphereMid d u w = sphereMid d w u := by simp only [sphereMid, add_comm]
  rw [norm_sub_rev, hcomm, norm_sub_sphereMid_sq hd hw hu (by rwa [add_comm]),
    add_comm w u, norm_sub_rev]

/-- Squared chord length contracts by at least `1 / 2` at each spherical bisection step. -/
theorem norm_sub_sphereMid_sq_le {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    ‖u - sphereMid d u w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by
  rw [norm_sub_sphereMid_sq hd hu hw hne]
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  have hden : 0 < 2 * d + ‖u + w‖ := by linarith
  have hfrac : d / (2 * d + ‖u + w‖) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)

/-- Squared chord length on the right sub-arc contracts by at least `1 / 2`. -/
theorem norm_sphereMid_sub_sq_le {d : ℝ} (hd : 0 < d) {u w : E}
    (hu : ‖u‖ = d) (hw : ‖w‖ = d) (hne : u + w ≠ 0) :
    ‖sphereMid d u w - w‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖u - w‖ ^ 2 := by
  rw [norm_sphereMid_sub_sq hd hu hw hne]
  have hpos : 0 < ‖u + w‖ := norm_pos_iff.mpr hne
  have hden : 0 < 2 * d + ‖u + w‖ := by linarith
  have hfrac : d / (2 * d + ‖u + w‖) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    linarith
  exact mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)

/-- Sharp boundary witness (`main.tex:290`): for antipodal points `w = -u`, the midpoint
`(u + w) / 2` is `0` and cannot be normalized to norm `d > 0`. -/
theorem antipodal_midpoint_zero (u : E) :
    (1 / 2 : ℝ) • (u + (-u)) = 0 ∧ sphereMid (1 : ℝ) u (-u) = 0 := by
  simp [sphereMid]

end SphereGeometry

/-! ### Algorithm 1 (`search_critical`) iteration and convergence (`main.tex:272-301`) -/

/-- Endpoint pair `(δy¹, δy²)` maintained by the `while` loop of Algorithm 1 (`search_critical`,
`main.tex:289-300`). -/
@[ext]
structure BisectState (E : Type*) where
  /-- Current endpoint `δy¹` with class `c¹`. -/
  u : E
  /-- Current endpoint `δy²` with class `c² ≠ c¹`. -/
  w : E

section BisectionAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One iteration of the `while` loop of Algorithm 1 (`main.tex:290-298`):
computes the normalized midpoint `m = sphereMid d st.u st.w`, queries `clf m`, and replaces
`st.u` if `clf m = clf st.u`, or replaces `st.w` otherwise. -/
noncomputable def bisectStep {C : ℕ} (clf : E → Fin C) (d : ℝ) (st : BisectState E) :
    BisectState E :=
  let m := sphereMid d st.u st.w
  if clf m = clf st.u then ⟨m, st.w⟩ else ⟨st.u, m⟩

/-- `k` iterations of Algorithm 1 starting from an initial bracket `st₀`. -/
noncomputable def bisectIter {C : ℕ} (clf : E → Fin C) (d : ℝ) (st₀ : BisectState E)
    (k : ℕ) : BisectState E :=
  (bisectStep clf d)^[k] st₀

/-- Validity invariant of a spherical bisection bracket `(u, w)` on the sphere of radius `d`. -/
def BisectState.IsValid {C : ℕ} (clf : E → Fin C) (d : ℝ) (st : BisectState E) : Prop :=
  ‖st.u‖ = d ∧ ‖st.w‖ = d ∧ st.u + st.w ≠ 0 ∧ clf st.u ≠ clf st.w

omit [InnerProductSpace ℝ E] in
/-- Characterization of `BisectState.IsValid`. -/
theorem BisectState.isValid_iff {C : ℕ} (clf : E → Fin C) (d : ℝ) (st : BisectState E) :
    st.IsValid clf d ↔ ‖st.u‖ = d ∧ ‖st.w‖ = d ∧ st.u + st.w ≠ 0 ∧ clf st.u ≠ clf st.w := by
  rfl

/-- One step of Algorithm 1 preserves `BisectState.IsValid` and halves squared chord length. -/
theorem bisectStep_invariant {C : ℕ} (clf : E → Fin C) {d : ℝ} (hd : 0 < d)
    {st : BisectState E} (hval : st.IsValid clf d) :
    (bisectStep clf d st).IsValid clf d ∧
    ‖(bisectStep clf d st).w - (bisectStep clf d st).u‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖st.w - st.u‖ ^ 2 := by
  obtain ⟨hu, hw, hne, hclf⟩ := hval
  simp only [bisectStep]
  split_ifs with hm
  · refine ⟨⟨norm_sphereMid (le_of_lt hd) hne, hw,
      sphereMid_add_right_ne_zero hd hu hw hne, ?_⟩, ?_⟩
    · rwa [hm]
    · rw [norm_sub_rev st.w (sphereMid d st.u st.w), norm_sub_rev st.w st.u]
      exact norm_sphereMid_sub_sq_le hd hu hw hne
  · refine ⟨⟨hu, norm_sphereMid (le_of_lt hd) hne,
      sphereMid_add_left_ne_zero hd hu hw hne, ?_⟩, ?_⟩
    · exact Ne.symm hm
    · rw [norm_sub_rev (sphereMid d st.u st.w) st.u, norm_sub_rev st.w st.u]
      exact norm_sub_sphereMid_sq_le hd hu hw hne

/-- **Algorithm 1 Loop Invariant Theorem** (`main.tex:289-300`):
for every `k : ℕ`, `bisectIter clf d st₀ k` remains on the sphere of radius `d`, stays
non-antipodal, separates distinct classes `clf u_k ≠ clf w_k`, and satisfies
`‖w_k - u_k‖² ≤ (1 / 2)^k * ‖w₀ - u₀‖²`. -/
theorem bisectIter_invariant {C : ℕ} (clf : E → Fin C) {d : ℝ} (hd : 0 < d)
    {st₀ : BisectState E} (hval : st₀.IsValid clf d) (k : ℕ) :
    (bisectIter clf d st₀ k).IsValid clf d ∧
    ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ k * ‖st₀.w - st₀.u‖ ^ 2 := by
  induction k with
  | zero =>
    simpa [bisectIter] using hval
  | succ k ih =>
    have hnext : bisectIter clf d st₀ (k + 1) = bisectStep clf d (bisectIter clf d st₀ k) :=
      Function.iterate_succ_apply' (bisectStep clf d) k st₀
    rw [hnext]
    obtain ⟨hv', hstep⟩ := bisectStep_invariant clf hd ih.1
    refine ⟨hv', ?_⟩
    calc
      ‖(bisectStep clf d (bisectIter clf d st₀ k)).w -
          (bisectStep clf d (bisectIter clf d st₀ k)).u‖ ^ 2
        ≤ (1 / 2 : ℝ) * ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ^ 2 := hstep
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ k * ‖st₀.w - st₀.u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih.2 (by norm_num)
      _ = (1 / 2 : ℝ) ^ (k + 1) * ‖st₀.w - st₀.u‖ ^ 2 := by ring

/-- **Algorithm 1 Termination & Query Complexity Bound** (`main.tex:289`):
whenever `4 * d² ≤ 2^k * ε²` (`ε > 0`), after `k` iterations (making `k` classifier queries
in the `while` loop), the chord length satisfies `‖w_k - u_k‖ ≤ ε`. -/
theorem bisectIter_chord_le_eps {C : ℕ} (clf : E → Fin C) {d ε : ℝ} (hd : 0 < d)
    (hε : 0 < ε) {st₀ : BisectState E} (hval : st₀.IsValid clf d) {k : ℕ}
    (hk : 4 * d ^ 2 ≤ 2 ^ k * ε ^ 2) :
    ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ≤ ε := by
  have hdiam : ‖st₀.w - st₀.u‖ ≤ 2 * d := by
    calc ‖st₀.w - st₀.u‖ ≤ ‖st₀.w‖ + ‖st₀.u‖ := norm_sub_le st₀.w st₀.u
      _ = 2 * d := by rw [hval.1, hval.2.1]; ring
  have hdiam_sq : ‖st₀.w - st₀.u‖ ^ 2 ≤ 4 * d ^ 2 := by
    nlinarith [norm_nonneg (st₀.w - st₀.u)]
  have hinv := (bisectIter_invariant clf hd hval k).2
  have h2pos : (0 : ℝ) < 2 ^ k := by positivity
  have hsq : ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ^ 2 ≤ ε ^ 2 := by
    calc
      ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ^ 2
        ≤ (1 / 2 : ℝ) ^ k * ‖st₀.w - st₀.u‖ ^ 2 := hinv
      _ ≤ (1 / 2 : ℝ) ^ k * (4 * d ^ 2) :=
          mul_le_mul_of_nonneg_left hdiam_sq (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ k * (2 ^ k * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = ε ^ 2 := by
          rw [one_div, inv_pow]
          field_simp [ne_of_gt h2pos]
  nlinarith [norm_nonneg ((bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u)]

private lemma bisectStep_dist_u_le {C : ℕ} (clf : E → Fin C) {d : ℝ} (hd : 0 < d)
    {st : BisectState E} (hval : st.IsValid clf d) :
    dist st.u (bisectStep clf d st).u ≤ ‖st.w - st.u‖ := by
  simp only [bisectStep]
  split_ifs
  · rw [dist_eq_norm]
    have hsq := norm_sub_sphereMid_sq_le hd hval.1 hval.2.1 hval.2.2.1
    have hle : ‖st.u - sphereMid d st.u st.w‖ ^ 2 ≤ ‖st.w - st.u‖ ^ 2 := by
      rw [norm_sub_rev st.w st.u]
      nlinarith [sq_nonneg ‖st.u - st.w‖]
    nlinarith [norm_nonneg (st.u - sphereMid d st.u st.w), norm_nonneg (st.w - st.u)]
  · rw [dist_self]
    exact norm_nonneg _

private lemma bisectIter_chord_le_geom {C : ℕ} (clf : E → Fin C) {d : ℝ} (hd : 0 < d)
    {st₀ : BisectState E} (hval : st₀.IsValid clf d) (k : ℕ) :
    ‖(bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u‖ ≤
      ‖st₀.w - st₀.u‖ * (1 / Real.sqrt 2) ^ k := by
  have hsq := (bisectIter_invariant clf hd hval k).2
  have hrhs_nonneg : 0 ≤ ‖st₀.w - st₀.u‖ * (1 / Real.sqrt 2) ^ k := by positivity
  have hrhs_sq : (‖st₀.w - st₀.u‖ * (1 / Real.sqrt 2) ^ k) ^ 2 =
      (1 / 2 : ℝ) ^ k * ‖st₀.w - st₀.u‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, one_div, inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div, mul_comm]
  nlinarith [norm_nonneg ((bisectIter clf d st₀ k).w - (bisectIter clf d st₀ k).u), hsq, hrhs_sq]

/-- **Algorithm 1 Convergence Theorem** (`main.tex:272-301`):
in any complete real inner product space `E`, for any continuous logit map `F : E → Fin C → ℝ`
(`C > 0`), Algorithm 1 starting from a valid non-antipodal bracket `st₀` produces sequences
`u_k, w_k` converging to a common limit point `p*` with `‖p*‖ = d` that is a weak critical point
between two distinct classes `c₁ ≠ c₂` (`F(p*)_{c₁} = F(p*)_{c₂} = max_c F(p*)_c`). -/
theorem bisectIter_converges_to_weak_critical [CompleteSpace E] {C : ℕ} [NeZero C]
    {F : E → Fin C → ℝ} (hF : Continuous F) {d : ℝ} (hd : 0 < d)
    {st₀ : BisectState E} (hval : st₀.IsValid (fun x => argmax (F x)) d) :
    ∃ (p : E) (c₁ c₂ : Fin C),
      ‖p‖ = d ∧
      Tendsto (fun k => (bisectIter (fun x => argmax (F x)) d st₀ k).u) atTop (𝓝 p) ∧
      Tendsto (fun k => (bisectIter (fun x => argmax (F x)) d st₀ k).w) atTop (𝓝 p) ∧
      IsWeakCriticalLogits (F p) c₁ c₂ := by
  let clf : E → Fin C := fun x => argmax (F x)
  let seq := bisectIter clf d st₀
  -- Step 1: `u_k` is Cauchy by geometric chord-length decay.
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    have : (1 : ℝ) ^ 2 < 2 := by norm_num
    exact (Real.lt_sqrt (by norm_num)).mpr this
  have hr_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    exact hsqrt2
  have hcauchy : CauchySeq fun k => (seq k).u := by
    refine cauchySeq_of_le_geometric (1 / Real.sqrt 2) ‖st₀.w - st₀.u‖ hr_lt fun k => ?_
    have hstep : seq (k + 1) = bisectStep clf d (seq k) :=
      Function.iterate_succ_apply' (bisectStep clf d) k st₀
    rw [hstep]
    exact le_trans (bisectStep_dist_u_le clf hd (bisectIter_invariant clf hd hval k).1)
      (bisectIter_chord_le_geom clf hd hval k)
  obtain ⟨p, hp_u⟩ := cauchySeq_tendsto_of_complete hcauchy
  -- Step 2: `w_k` converges to the same limit `p`, and `‖p‖ = d`.
  have hdiff_zero : Tendsto (fun k => (seq k).w - (seq k).u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun k => norm_nonneg _)
      (fun k => bisectIter_chord_le_geom clf hd hval k) ?_
    have hpow : Tendsto (fun k : ℕ => (1 / Real.sqrt 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt
    simpa using hpow.const_mul ‖st₀.w - st₀.u‖
  have hp_w : Tendsto (fun k => (seq k).w) atTop (𝓝 p) := by
    have hEq : (fun k => (seq k).w) = fun k => ((seq k).w - (seq k).u) + (seq k).u := by
      ext k; abel
    rw [hEq]
    simpa using hdiff_zero.add hp_u
  have hnorm_p : ‖p‖ = d := by
    have hlim : Tendsto (fun k => ‖(seq k).u‖) atTop (𝓝 ‖p‖) := hp_u.norm
    have hconst : (fun k => ‖(seq k).u‖) = fun _ => d :=
      funext fun k => (bisectIter_invariant clf hd hval k).1.1
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Step 3: Pigeonhole on the finite class-pair space `Fin C × Fin C`.
  obtain ⟨⟨c₁, c₂⟩, hinf⟩ := Finite.exists_infinite_fiber
    (fun k : ℕ => (clf (seq k).u, clf (seq k).w))
  have hfreq : ∀ N : ℕ, ∃ k > N, clf (seq k).u = c₁ ∧ clf (seq k).w = c₂ := by
    intro N
    have hset : Set.Infinite {k : ℕ | (clf (seq k).u, clf (seq k).w) = (c₁, c₂)} :=
      Set.infinite_coe_iff.mp hinf
    obtain ⟨k, hk, hgt⟩ := hset.exists_gt N
    exact ⟨k, hgt, Prod.mk.inj hk⟩
  obtain ⟨φ, hφ_mono, hφ_eq⟩ := Nat.exists_strictMono_subsequence hfreq
  have hne : c₁ ≠ c₂ := by
    have h0 := (bisectIter_invariant clf hd hval (φ 0)).1.2.2.2
    rw [(hφ_eq 0).1, (hφ_eq 0).2] at h0
    exact h0
  -- Step 4: Pass `argmax_spec` to the limit along the subsequence `φ`.
  have hFu : Tendsto (fun n => F (seq (φ n)).u) atTop (𝓝 (F p)) :=
    (hF.tendsto p).comp (hp_u.comp hφ_mono.tendsto_atTop)
  have hFw : Tendsto (fun n => F (seq (φ n)).w) atTop (𝓝 (F p)) :=
    (hF.tendsto p).comp (hp_w.comp hφ_mono.tendsto_atTop)
  have hmax1 : ∀ c : Fin C, F p c ≤ F p c₁ := by
    intro c
    have hle : ∀ n, F (seq (φ n)).u c ≤ F (seq (φ n)).u c₁ := fun n => by
      have hspec := argmax_spec (F (seq (φ n)).u) c
      change F (seq (φ n)).u c ≤ F (seq (φ n)).u (clf (seq (φ n)).u) at hspec
      rwa [(hφ_eq n).1] at hspec
    exact le_of_tendsto_of_tendsto
      ((continuous_apply c).tendsto (F p) |>.comp hFu)
      ((continuous_apply c₁).tendsto (F p) |>.comp hFu)
      (Eventually.of_forall hle)
  have hmax2 : ∀ c : Fin C, F p c ≤ F p c₂ := by
    intro c
    have hle : ∀ n, F (seq (φ n)).w c ≤ F (seq (φ n)).w c₂ := fun n => by
      have hspec := argmax_spec (F (seq (φ n)).w) c
      change F (seq (φ n)).w c ≤ F (seq (φ n)).w (clf (seq (φ n)).w) at hspec
      rwa [(hφ_eq n).2] at hspec
    exact le_of_tendsto_of_tendsto
      ((continuous_apply c).tendsto (F p) |>.comp hFw)
      ((continuous_apply c₂).tendsto (F p) |>.comp hFw)
      (Eventually.of_forall hle)
  exact ⟨p, c₁, c₂, hnorm_p, hp_u, hp_w,
    (isWeakCriticalLogits_iff (F p) c₁ c₂).mpr ⟨hne, le_antisymm (hmax2 c₁) (hmax1 c₂), hmax1⟩⟩

end BisectionAlgorithm

/-! ### Specialization of Algorithm 1 to `HybridNet` (`main.tex:272-301, 457, 468`) -/

/-- **Convergence of `search_critical` on `HybridNet` (`δy_ℓ` shift, Algorithm 1)**
(`main.tex:272-301`):
starting from any valid non-antipodal bracket `st₀` on the sphere of radius `d` in
`EuclideanSpace ℝ (Fin (N.preDim ℓ))`, Algorithm 1 converges to a sphere point `δ*` where
`v₀ + V(δy_ℓ = δ*)` is weakly critical between two distinct classes. -/
theorem HybridNet.search_critical_converges_deltaY (N : HybridNet) (v₀ : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) {d : ℝ} (hd : 0 < d)
    {st₀ : BisectState (EuclideanSpace ℝ (Fin (N.preDim ℓ)))}
    (hval : st₀.IsValid
      (fun δ => N.classify (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ))) d) :
    ∃ (δstar : EuclideanSpace ℝ (Fin (N.preDim ℓ))) (c₁ c₂ : Fin N.numClasses),
      ‖δstar‖ = d ∧
      Tendsto
        (fun k => (bisectIter
          (fun δ => N.classify (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ)))
          d st₀ k).u) atTop (𝓝 δstar) ∧
      Tendsto
        (fun k => (bisectIter
          (fun δ => N.classify (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ)))
          d st₀ k).w) atTop (𝓝 δstar) ∧
      N.IsWeakCritical (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δstar)) c₁ c₂ := by
  have : NeZero N.numClasses := N.numClasses_neZero
  have hcont : Continuous fun δ : EuclideanSpace ℝ (Fin (N.preDim ℓ)) =>
      N.evalLogits (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ)) :=
    (N.continuous_evalLogits_deltaY v₀ ℓ).comp (EuclideanSpace.equiv _ _).continuous
  have hclf : (fun δ : EuclideanSpace ℝ (Fin (N.preDim ℓ)) =>
      N.classify (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ))) =
      fun δ => argmax (N.evalLogits (v₀ + ShiftInput.ofDeltaY ℓ (EuclideanSpace.equiv _ _ δ))) :=
    funext fun δ => N.classify_eq _
  rw [hclf] at hval ⊢
  obtain ⟨δstar, c₁, c₂, hnorm, hu, hw, hweak⟩ :=
    bisectIter_converges_to_weak_critical hcont hd hval
  exact ⟨δstar, c₁, c₂, hnorm, hu, hw,
    (N.isWeakCritical_iff _ c₁ c₂).mpr ((isWeakCriticalLogits_iff _ c₁ c₂).mp hweak)⟩

/-- **Convergence of `search_critical` on `HybridNet` (`δz_ℓ` shift, Algorithm 3 lines 457, 468)**:
identical spherical bisection convergence when varying post-activation shifts `δz_ℓ`. -/
theorem HybridNet.search_critical_converges_deltaZ (N : HybridNet) (v₀ : ShiftInput N)
    (ℓ : Fin (N.numHidden + 1)) {d : ℝ} (hd : 0 < d)
    {st₀ : BisectState (EuclideanSpace ℝ (Fin (N.postDim ℓ)))}
    (hval : st₀.IsValid
      (fun δ => N.classify (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ))) d) :
    ∃ (δstar : EuclideanSpace ℝ (Fin (N.postDim ℓ))) (c₁ c₂ : Fin N.numClasses),
      ‖δstar‖ = d ∧
      Tendsto
        (fun k => (bisectIter
          (fun δ => N.classify (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ)))
          d st₀ k).u) atTop (𝓝 δstar) ∧
      Tendsto
        (fun k => (bisectIter
          (fun δ => N.classify (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ)))
          d st₀ k).w) atTop (𝓝 δstar) ∧
      N.IsWeakCritical (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δstar)) c₁ c₂ := by
  have : NeZero N.numClasses := N.numClasses_neZero
  have hcont : Continuous fun δ : EuclideanSpace ℝ (Fin (N.postDim ℓ)) =>
      N.evalLogits (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ)) :=
    (N.continuous_evalLogits_deltaZ v₀ ℓ).comp (EuclideanSpace.equiv _ _).continuous
  have hclf : (fun δ : EuclideanSpace ℝ (Fin (N.postDim ℓ)) =>
      N.classify (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ))) =
      fun δ => argmax (N.evalLogits (v₀ + ShiftInput.ofDeltaZ ℓ (EuclideanSpace.equiv _ _ δ))) :=
    funext fun δ => N.classify_eq _
  rw [hclf] at hval ⊢
  obtain ⟨δstar, c₁, c₂, hnorm, hu, hw, hweak⟩ :=
    bisectIter_converges_to_weak_critical hcont hd hval
  exact ⟨δstar, c₁, c₂, hnorm, hu, hw,
    (N.isWeakCritical_iff _ c₁ c₂).mpr ((isWeakCriticalLogits_iff _ c₁ c₂).mp hweak)⟩

/-- Sharp reachability witness (`main.tex:205`): on a 2-layer network whose final linear weights
are zero and whose bias is `(1, 0)`, shifting any hidden layer `ℓ = 0` cannot produce a critical
point, showing that line 205's claim ("a critical point can always be found") requires at least
two classes to be reachable by varying the chosen layer. -/
theorem constant_classifier_no_critical_point :
    ∃ (N : HybridNet) (v₀ : ShiftInput N) (ℓ : Fin (N.numHidden + 1)),
      ℓ ≠ N.lastLayer ∧
      ∀ (δ : Fin (N.preDim ℓ) → ℝ) (c₁ c₂ : Fin N.numClasses),
        ¬ N.IsWeakCritical (v₀ + ShiftInput.ofDeltaY ℓ δ) c₁ c₂ := by
  let N : HybridNet :=
    { inDim := 1
      numHidden := 1
      preDim := fun _ => 2
      postDim := fun _ => 2
      numClasses_pos := by norm_num
      wIn := fun _ => 0
      wPrev := fun _ _ _ => 0
      bias := fun _ => ![1, 0]
      activation := fun ℓ => if ℓ.val = 0 then .relu rfl else .identity rfl }
  refine ⟨N, 0, ⟨0, by norm_num⟩, by decide, fun δ c₁ c₂ hcrit => ?_⟩
  have hlog : ∀ c : Fin 2, N.evalLogits (0 + ShiftInput.ofDeltaY ⟨0, by norm_num⟩ δ) c =
      (![(1 : ℝ), 0]) c := by
    intro c
    rw [N.evalLogits_eq, N.evalPre_eq]
    simp [N]
  have h01 : N.evalLogits (0 + ShiftInput.ofDeltaY ⟨0, by norm_num⟩ δ) ⟨0, by norm_num⟩ = 1 := by
    simpa using hlog ⟨0, by norm_num⟩
  have h02 : N.evalLogits (0 + ShiftInput.ofDeltaY ⟨0, by norm_num⟩ δ) ⟨1, by norm_num⟩ = 0 := by
    simpa using hlog ⟨1, by norm_num⟩
  obtain ⟨hne, heq, _⟩ := (N.isWeakCritical_iff _ c₁ c₂).mp hcrit
  fin_cases c₁ <;> fin_cases c₂
  · exact hne rfl
  · linarith
  · linarith
  · exact hne rfl

end Papers.arxiv_2209_06373
