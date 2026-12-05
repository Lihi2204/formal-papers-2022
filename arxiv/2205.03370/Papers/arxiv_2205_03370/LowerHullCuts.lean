module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03370.EnvelopeRider
public import Papers.arxiv_2205_03370.TighteningScreening
public import Papers.arxiv_2205_03370.QuantileCuts

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Planar Upper/Lower Hulls and Jarvis March Convexification

This module formalizes Definition 2.4 (planar lower and upper hulls) and Algorithm 3
(`\ref{alg:JarvisMarch}`, Jarvis March lower-hull convexification on presorted point lists) of
Porras, Domínguez, Morales, and Pineda (`arXiv:2205.03370`, `arXiv.tex`, lines 306–342). Corollary
2.5, `TS+V(κ)` coupling, and Theorem 2.6 appear in `RowConvexHull.lean`.

## Main declarations

- `secantSlope`, `secantEval`: planar secant slope and affine secant evaluation.
- `IsLowerHullEdge`, `IsUpperHullEdge`, `lowerHullSet`, `upperHullSet`: planar lower and upper
  hulls of a point set inside its convex hull.
- `jarvisMarchLowerHull`: Jarvis March lower-hull convexification algorithm on presorted planar
  point lists, together with endpoint, sublist, monotone-slope, global supporting-edge, and
  minimum-ordinate vertex theorems.

## Source correspondence

- Definition 2.4 (`arXiv.tex`, lines 308–310): `IsLowerHullEdge`, `IsUpperHullEdge`,
  `lowerHullSet`, `upperHullSet`, `lowerHullSet_subset_convexHull`,
  `upperHullSet_subset_convexHull`.
- Algorithm 3 (`\ref{alg:JarvisMarch}`, `arXiv.tex`, lines 326–342): `jarvisMarchLowerHull`,
  `two_le_length_jarvisMarchLowerHull`, `jarvisMarchLowerHull_getElem_zero`,
  `jarvisMarchLowerHull_getLast`, `jarvisMarchLowerHull_sublist`,
  `jarvisMarchLowerHull_isChain_fst_lt`, `jarvisMarchLowerHull_secantSlope_mono`,
  `jarvisMarchLowerHull_isLowerHullEdge`, `mem_jarvisMarchLowerHull_of_forall_snd_lt`,
  `exists_mem_jarvisMarchLowerHull_snd_eq_of_forall_snd_le`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

/-! ### 1. Planar Secant Geometry and Upper/Lower Hulls of a Point Set -/

/-- Secant slope `(q.2 - p.2) / (q.1 - p.1)` between two planar points `p` and `q`. -/
noncomputable def secantSlope (p q : ℝ × ℝ) : ℝ :=
  (q.2 - p.2) / (q.1 - p.1)

theorem secantSlope_def :
    secantSlope = fun p q : ℝ × ℝ ↦ (q.2 - p.2) / (q.1 - p.1) := by rfl

@[simp, grind =]
theorem secantSlope_apply (p q : ℝ × ℝ) :
    secantSlope p q = (q.2 - p.2) / (q.1 - p.1) := by rfl

/-- Symmetry of planar secant slope. -/
theorem secantSlope_comm (p q : ℝ × ℝ) :
    secantSlope p q = secantSlope q p := by
  rw [secantSlope_apply, secantSlope_apply, ← neg_sub q.2 p.2, ← neg_sub q.1 p.1, neg_div_neg_eq]

/-- Affine secant line evaluation `p.2 + secantSlope p q * (z - p.1)` at coordinate `z`. -/
noncomputable def secantEval (p q : ℝ × ℝ) (z : ℝ) : ℝ :=
  p.2 + secantSlope p q * (z - p.1)

theorem secantEval_def :
    secantEval = fun (p q : ℝ × ℝ) (z : ℝ) ↦ p.2 + secantSlope p q * (z - p.1) := by rfl

@[simp, grind =]
theorem secantEval_apply (p q : ℝ × ℝ) (z : ℝ) :
    secantEval p q z = p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (z - p.1) := by rfl

theorem secantEval_eq_add_secantSlope_mul (p q : ℝ × ℝ) (z : ℝ) :
    secantEval p q z = p.2 + secantSlope p q * (z - p.1) := by rfl

theorem secantEval_fst (p q : ℝ × ℝ) : secantEval p q p.1 = p.2 := by
  simp [secantEval_apply]

theorem secantEval_snd {p q : ℝ × ℝ} (hne : p.1 ≠ q.1) : secantEval p q q.1 = q.2 := by
  have hsub : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [secantEval_apply, div_mul_cancel₀ _ hsub]
  ring

theorem continuous_secantEval (p q : ℝ × ℝ) : Continuous (secantEval p q) := by
  rw [show secantEval p q = fun z ↦ p.2 + secantSlope p q * (z - p.1) from rfl]
  fun_prop

/-- Affinity of `secantEval p q` with respect to convex/affine combinations. -/
theorem secantEval_affine_comb (p q : ℝ × ℝ) {u v z₁ z₂ : ℝ} (huv : u + v = 1) :
    secantEval p q (u * z₁ + v * z₂) = u * secantEval p q z₁ + v * secantEval p q z₂ := by
  simp only [secantEval_eq_add_secantSlope_mul]
  calc
    p.2 + secantSlope p q * (u * z₁ + v * z₂ - p.1)
      = (u + v) * p.2 + secantSlope p q * (u * z₁ + v * z₂ - (u + v) * p.1) := by
          rw [huv]; ring
    _ = u * (p.2 + secantSlope p q * (z₁ - p.1)) +
          v * (p.2 + secantSlope p q * (z₂ - p.1)) := by ring

/-- Strict three-chord slope comparison (`<`) for ordered horizontal coordinates `p.1 < q.1 < r.1`.
-/
private lemma secantSlope_lt_iff_three_chord {p q r : ℝ × ℝ}
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) :
    secantSlope p q < secantSlope p r ↔ secantSlope p q < secantSlope q r := by
  have h1 : 0 < q.1 - p.1 := sub_pos.mpr hpq
  have h2 : 0 < r.1 - q.1 := sub_pos.mpr hqr
  have h3 : 0 < r.1 - p.1 := sub_pos.mpr (hpq.trans hqr)
  rw [secantSlope_apply, secantSlope_apply, secantSlope_apply, div_lt_div_iff₀ h1 h3,
    div_lt_div_iff₀ h1 h2]
  constructor <;> intro h <;> nlinarith

/-- Predicate stating that `[p, q]` is a lower-hull edge of `P`: `p.1 < q.1`, the segment `[p, q]`
is contained in `convexHull ℝ P`, and the affine line through `p` and `q` lies on or below every
point in `P`. -/
def IsLowerHullEdge (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
    ∀ pt ∈ P, p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1) ≤ pt.2

theorem isLowerHullEdge_def (P : Set (ℝ × ℝ)) :
    IsLowerHullEdge P = fun p q ↦
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
        ∀ pt ∈ P, p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1) ≤ pt.2 := by rfl

@[simp, grind =]
theorem isLowerHullEdge_iff (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    IsLowerHullEdge P p q ↔
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
        ∀ pt ∈ P, p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1) ≤ pt.2 := by rfl

theorem isLowerHullEdge_iff_secantEval (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    IsLowerHullEdge P p q ↔
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧ ∀ pt ∈ P, secantEval p q pt.1 ≤ pt.2 := by rfl

/-- Predicate stating that `[p, q]` is an upper-hull edge of `P`: `p.1 < q.1`, the segment `[p, q]`
is contained in `convexHull ℝ P`, and the affine line through `p` and `q` lies on or above every
point in `P`. -/
def IsUpperHullEdge (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
    ∀ pt ∈ P, pt.2 ≤ p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1)

theorem isUpperHullEdge_def (P : Set (ℝ × ℝ)) :
    IsUpperHullEdge P = fun p q ↦
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
        ∀ pt ∈ P, pt.2 ≤ p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1) := by rfl

@[simp, grind =]
theorem isUpperHullEdge_iff (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    IsUpperHullEdge P p q ↔
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧
        ∀ pt ∈ P, pt.2 ≤ p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (pt.1 - p.1) := by rfl

theorem isUpperHullEdge_iff_secantEval (P : Set (ℝ × ℝ)) (p q : ℝ × ℝ) :
    IsUpperHullEdge P p q ↔
      p.1 < q.1 ∧ segment ℝ p q ⊆ convexHull ℝ P ∧ ∀ pt ∈ P, pt.2 ≤ secantEval p q pt.1 := by rfl

/-- Every lower-hull edge of `P` also lies on or below every point in `convexHull ℝ P`. -/
theorem IsLowerHullEdge.secantEval_le_of_mem_convexHull {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : IsLowerHullEdge P p q) {pt : ℝ × ℝ} (hpt : pt ∈ convexHull ℝ P) :
    secantEval p q pt.1 ≤ pt.2 := by
  let H : Set (ℝ × ℝ) := {w : ℝ × ℝ | secantEval p q w.1 ≤ w.2}
  have hsub : P ⊆ H := fun w hw ↦ h.2.2 w hw
  have hconv : Convex ℝ H := by
    rintro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ u v hu hv huv
    change secantEval p q (u * z₁ + v * z₂) ≤ u * t₁ + v * t₂
    rw [secantEval_affine_comb p q huv]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)
  exact convexHull_min hsub hconv hpt

/-- Every upper-hull edge of `P` also lies on or above every point in `convexHull ℝ P`. -/
theorem IsUpperHullEdge.le_secantEval_of_mem_convexHull {P : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (h : IsUpperHullEdge P p q) {pt : ℝ × ℝ} (hpt : pt ∈ convexHull ℝ P) :
    pt.2 ≤ secantEval p q pt.1 := by
  let H : Set (ℝ × ℝ) := {w : ℝ × ℝ | w.2 ≤ secantEval p q w.1}
  have hsub : P ⊆ H := fun w hw ↦ h.2.2 w hw
  have hconv : Convex ℝ H := by
    rintro ⟨z₁, t₁⟩ h₁ ⟨z₂, t₂⟩ h₂ u v hu hv huv
    change u * t₁ + v * t₂ ≤ secantEval p q (u * z₁ + v * z₂)
    rw [secantEval_affine_comb p q huv]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)
  exact convexHull_min hsub hconv hpt

/-- Planar lower hull of `P`: union of all lower-hull edge segments `[p, q]` of `convexHull ℝ P`. -/
def lowerHullSet (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ (p : ℝ × ℝ) (q : ℝ × ℝ) (_ : IsLowerHullEdge P p q), segment ℝ p q

theorem lowerHullSet_def (P : Set (ℝ × ℝ)) :
    lowerHullSet P = ⋃ (p : ℝ × ℝ) (q : ℝ × ℝ) (_ : IsLowerHullEdge P p q), segment ℝ p q := by rfl

@[simp, grind =]
theorem mem_lowerHullSet_iff (P : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ lowerHullSet P ↔ ∃ p q : ℝ × ℝ, IsLowerHullEdge P p q ∧ x ∈ segment ℝ p q := by
  simp [lowerHullSet_def]

/-- The lower hull of `P` is contained in `convexHull ℝ P`. -/
theorem lowerHullSet_subset_convexHull (P : Set (ℝ × ℝ)) :
    lowerHullSet P ⊆ convexHull ℝ P := by
  intro x hx
  rcases (mem_lowerHullSet_iff P x).mp hx with ⟨p, q, hpq, hseg⟩
  exact hpq.2.1 hseg

/-- Planar upper hull of `P`: union of all upper-hull edge segments `[p, q]` of `convexHull ℝ P`. -/
def upperHullSet (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  ⋃ (p : ℝ × ℝ) (q : ℝ × ℝ) (_ : IsUpperHullEdge P p q), segment ℝ p q

theorem upperHullSet_def (P : Set (ℝ × ℝ)) :
    upperHullSet P = ⋃ (p : ℝ × ℝ) (q : ℝ × ℝ) (_ : IsUpperHullEdge P p q), segment ℝ p q := by rfl

@[simp, grind =]
theorem mem_upperHullSet_iff (P : Set (ℝ × ℝ)) (x : ℝ × ℝ) :
    x ∈ upperHullSet P ↔ ∃ p q : ℝ × ℝ, IsUpperHullEdge P p q ∧ x ∈ segment ℝ p q := by
  simp [upperHullSet_def]

/-- The upper hull of `P` is contained in `convexHull ℝ P`. -/
theorem upperHullSet_subset_convexHull (P : Set (ℝ × ℝ)) :
    upperHullSet P ⊆ convexHull ℝ P := by
  intro x hx
  rcases (mem_upperHullSet_iff P x).mp hx with ⟨p, q, hpq, hseg⟩
  exact hpq.2.1 hseg

/-! ### 2. Jarvis March Lower-Hull Convexification Algorithm -/

private noncomputable def jarvisNextIdx (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i + 1 < pts.length) :
    Fin pts.length := by
  classical
  let cands : Finset (Fin pts.length) := Finset.univ.filter (fun r ↦ i < r.1)
  have hcands : cands.Nonempty :=
    ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i⟩⟩
  let minSlope : ℝ := cands.inf' hcands (fun r ↦ secantSlope pts[i] pts[r.1])
  let best : Finset (Fin pts.length) :=
    cands.filter (fun r ↦ secantSlope pts[i] pts[r.1] = minSlope)
  have hbest : best.Nonempty := by
    obtain ⟨r₀, hr₀, heq⟩ :=
      Finset.exists_mem_eq_inf' hcands (fun r ↦ secantSlope pts[i] pts[r.1])
    exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, heq.symm⟩⟩
  exact best.max' hbest

private lemma jarvisNextIdx_props (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i + 1 < pts.length) :
    let next := (jarvisNextIdx pts i hi).1
    i < next ∧ next < pts.length ∧
      (∀ r : ℕ, (hr : r < pts.length) → i < r →
        secantSlope pts[i] pts[next] ≤ secantSlope pts[i] pts[r]) ∧
      (∀ r : ℕ, (hr : r < pts.length) → next < r →
        secantSlope pts[i] pts[next] < secantSlope pts[i] pts[r]) := by
  classical
  dsimp only [jarvisNextIdx]
  set cands : Finset (Fin pts.length) := Finset.univ.filter (fun r ↦ i < r.1)
  have hcands : cands.Nonempty :=
    ⟨⟨i + 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self i⟩⟩
  set minSlope : ℝ := cands.inf' hcands (fun r ↦ secantSlope pts[i] pts[r.1])
  set best : Finset (Fin pts.length) :=
    cands.filter (fun r ↦ secantSlope pts[i] pts[r.1] = minSlope)
  have hbest : best.Nonempty := by
    obtain ⟨r₀, hr₀, heq⟩ :=
      Finset.exists_mem_eq_inf' hcands (fun r ↦ secantSlope pts[i] pts[r.1])
    exact ⟨r₀, Finset.mem_filter.mpr ⟨hr₀, heq.symm⟩⟩
  set m := best.max' hbest
  have hm_mem : m ∈ best := Finset.max'_mem best hbest
  have hm_cand : m ∈ cands := (Finset.mem_filter.mp hm_mem).1
  have hm_slope : secantSlope pts[i] pts[m.1] = minSlope := (Finset.mem_filter.mp hm_mem).2
  have hm_gt : i < m.1 := (Finset.mem_filter.mp hm_cand).2
  refine ⟨hm_gt, m.2, ?_, ?_⟩
  · intro r hr hir
    have hr_cand : (⟨r, hr⟩ : Fin pts.length) ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
    rw [hm_slope]
    exact Finset.inf'_le (fun u : Fin pts.length ↦ secantSlope pts[i] pts[u.1]) hr_cand
  · intro r hr hmr
    have hir : i < r := hm_gt.trans hmr
    have hr_cand : (⟨r, hr⟩ : Fin pts.length) ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩
    have hle : secantSlope pts[i] pts[m.1] ≤ secantSlope pts[i] pts[r] := by
      rw [hm_slope]
      exact Finset.inf'_le (fun u : Fin pts.length ↦ secantSlope pts[i] pts[u.1]) hr_cand
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hr_best : (⟨r, hr⟩ : Fin pts.length) ∈ best :=
      Finset.mem_filter.mpr ⟨hr_cand, heq.symm.trans hm_slope⟩
    have hle_max : (⟨r, hr⟩ : Fin pts.length) ≤ m := Finset.le_max' best ⟨r, hr⟩ hr_best
    exact (Nat.not_le_of_gt hmr) hle_max

private noncomputable def jarvisIdxChain (pts : List (ℝ × ℝ)) (i : ℕ) (_hi : i < pts.length) :
    List ℕ :=
  if hstep : i + 1 < pts.length then
    let next := jarvisNextIdx pts i hstep
    i :: jarvisIdxChain pts next.1 next.2
  else
    [i]
termination_by pts.length - 1 - i
decreasing_by
  have hgt := (jarvisNextIdx_props pts i hstep).1
  have _hlt := (jarvisNextIdx_props pts i hstep).2.1
  omega

/-- Jarvis March algorithm computing the lower-hull vertex chain of a presorted planar point list
`pts` (`z^0 < ... < z^R`): starts at `pts[0]` and iteratively appends the subsequent vertex
minimizing secant slope from the current hull vertex (breaking ties by largest index so interior
collinear vertices are skipped) until reaching the final point. -/
noncomputable def jarvisMarchLowerHull (pts : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  if h0 : 0 < pts.length then
    (jarvisIdxChain pts 0 h0).map (fun idx ↦ pts[idx]?.getD (0, 0))
  else
    []

private lemma jarvisMarchLowerHull_def (pts : List (ℝ × ℝ)) :
    jarvisMarchLowerHull pts =
      if h0 : 0 < pts.length then
        (jarvisIdxChain pts 0 h0).map (fun idx ↦ pts[idx]?.getD (0, 0))
      else
        [] := by rfl

@[simp]
theorem jarvisMarchLowerHull_nil : jarvisMarchLowerHull [] = [] := by
  simp [jarvisMarchLowerHull_def]

private lemma jarvisIdxChain_eq_ite (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    jarvisIdxChain pts i hi =
      if hstep : i + 1 < pts.length then
        let next := jarvisNextIdx pts i hstep
        i :: jarvisIdxChain pts next.1 next.2
      else
        [i] := by
  conv_lhs => rw [jarvisIdxChain]

private lemma jarvisIdxChain_ne_nil (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    jarvisIdxChain pts i hi ≠ [] := by
  rw [jarvisIdxChain_eq_ite]
  split_ifs <;> simp

private lemma jarvisIdxChain_head (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    (jarvisIdxChain pts i hi).head (jarvisIdxChain_ne_nil pts i hi) = i := by
  have hunf := jarvisIdxChain_eq_ite pts i hi
  split_ifs at hunf with hstep <;> simp [hunf]

private lemma jarvisIdxChain_induction (pts : List (ℝ × ℝ))
    (P : (i : ℕ) → i < pts.length → List ℕ → Prop)
    (hbase : ∀ (i : ℕ) (hi : i < pts.length), ¬ (i + 1 < pts.length) → P i hi [i])
    (hstep : ∀ (i : ℕ) (hi : i < pts.length) (hs : i + 1 < pts.length),
      P (jarvisNextIdx pts i hs).1 (jarvisNextIdx pts i hs).2
        (jarvisIdxChain pts (jarvisNextIdx pts i hs).1 (jarvisNextIdx pts i hs).2) →
      P i hi (i :: jarvisIdxChain pts (jarvisNextIdx pts i hs).1 (jarvisNextIdx pts i hs).2))
    (i : ℕ) (hi : i < pts.length) :
    P i hi (jarvisIdxChain pts i hi) := by
  generalize hrem : pts.length - 1 - i = d
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    have hunf := jarvisIdxChain_eq_ite pts i hi
    split_ifs at hunf with hs
    · dsimp only at hunf
      set next := jarvisNextIdx pts i hs
      have hgt := (jarvisNextIdx_props pts i hs).1
      have _hlt := next.2
      have hd_lt : pts.length - 1 - next.1 < d := by omega
      rw [hunf]
      exact hstep i hi hs (ih _ hd_lt next.1 next.2 rfl)
    · rw [hunf]
      exact hbase i hi hs

private lemma jarvisIdxChain_getLast (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    (jarvisIdxChain pts i hi).getLast (jarvisIdxChain_ne_nil pts i hi) = pts.length - 1 := by
  refine jarvisIdxChain_induction pts
    (fun i hi L ↦ ∀ hne : L ≠ [], L.getLast hne = pts.length - 1)
    (fun i hi hs _ ↦ by simp only [List.getLast_singleton]; omega)
    (fun i hi hs ih hne ↦ ?_) i hi (jarvisIdxChain_ne_nil pts i hi)
  have hne' := jarvisIdxChain_ne_nil pts (jarvisNextIdx pts i hs).1 (jarvisNextIdx pts i hs).2
  rw [List.getLast_cons hne']
  exact ih hne'

private lemma jarvisIdxChain_isChain_step (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    List.IsChain
      (fun a b ↦ ∃ ha : a + 1 < pts.length, b = (jarvisNextIdx pts a ha).1)
      (jarvisIdxChain pts i hi) := by
  refine jarvisIdxChain_induction pts
    (fun _ _ L ↦ List.IsChain
      (fun a b ↦ ∃ ha : a + 1 < pts.length, b = (jarvisNextIdx pts a ha).1) L)
    (fun i _ _ ↦ List.isChain_singleton i)
    (fun i _ hs ih ↦ ?_) i hi
  rw [List.isChain_cons]
  refine ⟨fun b hb ↦ ?_, ih⟩
  have hne := jarvisIdxChain_ne_nil pts (jarvisNextIdx pts i hs).1 (jarvisNextIdx pts i hs).2
  rw [List.head?_eq_some_head hne, Option.mem_def, Option.some.injEq] at hb
  exact ⟨hs, hb.symm.trans (jarvisIdxChain_head pts _ _)⟩

private lemma jarvisIdxChain_forall_lt (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    ∀ idx ∈ jarvisIdxChain pts i hi, idx < pts.length := by
  refine jarvisIdxChain_induction pts
    (fun _ _ L ↦ ∀ idx ∈ L, idx < pts.length)
    (fun i hi _ idx hidx ↦ by rcases List.mem_singleton.mp hidx with rfl; exact hi)
    (fun i hi _ ih idx hidx ↦ ?_) i hi
  rcases List.mem_cons.mp hidx with rfl | hmem
  · exact hi
  · exact ih idx hmem

private lemma jarvisIdxChain_isChain_lt (pts : List (ℝ × ℝ)) (i : ℕ) (hi : i < pts.length) :
    List.IsChain (· < ·) (jarvisIdxChain pts i hi) :=
  (jarvisIdxChain_isChain_step pts i hi).imp fun _ _ ⟨ha, hb⟩ ↦
    hb ▸ (jarvisNextIdx_props pts _ ha).1

private lemma isChain_getElem_rel {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, List.IsChain R L → ∀ (q : ℕ) (hq : q + 1 < L.length), R L[q] L[q + 1]
  | [], _, _, hq => by simp at hq
  | [_], _, _, hq => by simp at hq
  | a :: b :: _, hchain, 0, _ => (List.isChain_cons.mp hchain).1 b (by simp)
  | _ :: b :: rest, hchain, q + 1, hq =>
      isChain_getElem_rel (List.isChain_cons.mp hchain).2 q (Nat.lt_of_succ_lt_succ hq)

private lemma isChain_strict_lt_of_lt {α : Type*} {R : α → α → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z) {L : List α} (hc : List.IsChain R L) :
    ∀ {a b : ℕ} (ha : a < b) (hb : b < L.length), R L[a] L[b] := by
  intro a b hab hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero =>
    simpa [Nat.add_assoc] using isChain_getElem_rel hc a (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := isChain_getElem_rel hc (a + d + 1) (by omega)
    simpa [Nat.add_assoc] using htrans h1 h2

private lemma sublist_map_of_strictMono_indices {α : Type*} (d : α) :
    ∀ (pts : List α) (idxs : List ℕ),
      (∀ k ∈ idxs, k < pts.length) → List.IsChain (· < ·) idxs →
      List.Sublist (idxs.map (fun k ↦ pts[k]?.getD d)) pts
  | [], [], _, _ => List.Sublist.slnil
  | [], k :: _, hlt, _ => by have := hlt k (by simp); simp at this
  | _ :: _, [], _, _ => List.nil_sublist _
  | a :: as, 0 :: ks, hlt, hc => by
      have hpos : ∀ u ∈ ks, 0 < u := by
        intro u hu
        rcases List.getElem_of_mem hu with ⟨j, hj, rfl⟩
        have hlt0 := isChain_strict_lt_of_lt (R := (· < ·)) (fun h1 h2 ↦ Nat.lt_trans h1 h2)
          hc (a := 0) (b := j + 1) (Nat.zero_lt_succ j) (by simp; omega)
        simpa using hlt0
      let ks' := ks.map (· - 1)
      have hlt' : ∀ j ∈ ks', j < as.length := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩
        have h1 := hpos u hu
        have h2 := hlt u (by simp [hu])
        simp at h2; omega
      have hc' : List.IsChain (· < ·) ks' := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < ks.length := by simpa [ks'] using hi
        have hu1 := hpos ks[i] (List.getElem_mem _)
        have hrel := isChain_getElem_rel (List.isChain_cons.mp hc).2 i hi'
        simp only [ks', List.getElem_map]
        omega
      have ih := sublist_map_of_strictMono_indices d as ks' hlt' hc'
      have hmap : ks.map (fun k ↦ (a :: as)[k]?.getD d) = ks'.map (fun k ↦ as[k]?.getD d) := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu ↦ ?_
        rcases Nat.exists_eq_succ_of_ne_zero (hpos u hu).ne' with ⟨v, rfl⟩
        simp
      rw [List.map_cons, hmap]
      exact List.Sublist.cons_cons a ih
  | a :: as, (k + 1) :: ks, hlt, hc => by
      have hpos : ∀ u ∈ (k + 1) :: ks, 0 < u := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact Nat.zero_lt_succ k
        · rcases List.getElem_of_mem hu with ⟨j, hj, rfl⟩
          have hlt0 := isChain_strict_lt_of_lt (R := (· < ·)) (fun h1 h2 ↦ Nat.lt_trans h1 h2)
            hc (a := 0) (b := j + 1) (Nat.zero_lt_succ j) (by simp; omega)
          simp at hlt0; omega
      let idxs' := ((k + 1) :: ks).map (· - 1)
      have hlt' : ∀ j ∈ idxs', j < as.length := by
        intro j hj
        rcases List.mem_map.mp hj with ⟨u, hu, rfl⟩
        have h1 := hpos u hu
        have h2 := hlt u hu
        simp at h2; omega
      have hc' : List.IsChain (· < ·) idxs' := by
        rw [List.isChain_iff_getElem]
        intro i hi
        have hi' : i + 1 < ((k + 1) :: ks).length := by simpa [idxs'] using hi
        have hu1 := hpos ((k + 1) :: ks)[i] (List.getElem_mem _)
        have hrel := isChain_getElem_rel hc i hi'
        simp only [idxs', List.getElem_map]
        omega
      have ih := sublist_map_of_strictMono_indices d as idxs' hlt' hc'
      have hmap : ((k + 1) :: ks).map (fun u ↦ (a :: as)[u]?.getD d) =
          idxs'.map (fun j ↦ as[j]?.getD d) := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu ↦ ?_
        rcases Nat.exists_eq_succ_of_ne_zero (hpos u hu).ne' with ⟨v, rfl⟩
        simp
      rw [hmap]
      exact List.Sublist.cons a ih

private lemma jarvisMarchLowerHull_eq_map {pts : List (ℝ × ℝ)} (h0 : 0 < pts.length) :
    jarvisMarchLowerHull pts = (jarvisIdxChain pts 0 h0).map (fun idx ↦ pts[idx]?.getD (0, 0)) := by
  rw [jarvisMarchLowerHull_def]
  split_ifs
  rfl

private lemma jarvisMarchLowerHull_length {pts : List (ℝ × ℝ)} (h0 : 0 < pts.length) :
    (jarvisMarchLowerHull pts).length = (jarvisIdxChain pts 0 h0).length := by
  rw [jarvisMarchLowerHull_eq_map h0, List.length_map]

/-- For any list `pts` with `2 ≤ pts.length`, `jarvisMarchLowerHull pts` has at least `2`
vertices. -/
theorem two_le_length_jarvisMarchLowerHull {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length) :
    2 ≤ (jarvisMarchLowerHull pts).length := by
  have h0 : 0 < pts.length := by omega
  have hstep : 0 + 1 < pts.length := by omega
  rw [jarvisMarchLowerHull_length h0]
  have hunf := jarvisIdxChain_eq_ite pts 0 h0
  simp only [hstep, ↓reduceDIte] at hunf
  rw [hunf, List.length_cons]
  have hne := jarvisIdxChain_ne_nil pts (jarvisNextIdx pts 0 hstep).1
    (jarvisNextIdx pts 0 hstep).2
  have hpos := List.length_pos_iff.mpr hne
  omega

theorem jarvisMarchLowerHull_ne_nil {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length) :
    jarvisMarchLowerHull pts ≠ [] :=
  List.length_pos_iff.mp (by have := two_le_length_jarvisMarchLowerHull h2; omega)

/-- The initial vertex of `jarvisMarchLowerHull pts` equals `pts[0]`. -/
theorem jarvisMarchLowerHull_getElem_zero {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length) :
    (jarvisMarchLowerHull pts)[0]'(by
      have := two_le_length_jarvisMarchLowerHull h2; omega) = pts[0] := by
  have h0 : 0 < pts.length := by omega
  have hstep : 0 + 1 < pts.length := by omega
  have hunf := jarvisIdxChain_eq_ite pts 0 h0
  simp only [hstep, ↓reduceDIte] at hunf
  have hmap := jarvisMarchLowerHull_eq_map h0
  simp only [hmap, hunf, List.map_cons, List.getElem_cons_zero]
  simp [h0]

/-- The final vertex of `jarvisMarchLowerHull pts` equals `pts.getLast`. -/
theorem jarvisMarchLowerHull_getLast {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length) :
    (jarvisMarchLowerHull pts).getLast (jarvisMarchLowerHull_ne_nil h2) =
      pts.getLast (List.length_pos_iff.mp (by omega)) := by
  have h0 : 0 < pts.length := by omega
  have hlast_idx := jarvisIdxChain_getLast pts 0 h0
  have heq := jarvisMarchLowerHull_eq_map h0
  have hne_map : ((jarvisIdxChain pts 0 h0).map (fun idx ↦ pts[idx]?.getD (0, 0))) ≠ [] :=
    by simpa [heq] using jarvisMarchLowerHull_ne_nil h2
  have hlast_map := List.getLast_map (f := fun idx ↦ pts[idx]?.getD (0, 0)) hne_map
  have hsub : (jarvisMarchLowerHull pts).getLast (jarvisMarchLowerHull_ne_nil h2) =
      ((jarvisIdxChain pts 0 h0).map (fun idx ↦ pts[idx]?.getD (0, 0))).getLast hne_map := by
    congr 1
  rw [hsub, hlast_map, hlast_idx]
  have hlt : pts.length - 1 < pts.length := by omega
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getLast_eq_getElem]

/-- `jarvisMarchLowerHull pts` is a sublist of `pts`. -/
theorem jarvisMarchLowerHull_sublist (pts : List (ℝ × ℝ)) :
    List.Sublist (jarvisMarchLowerHull pts) pts := by
  by_cases h0 : 0 < pts.length
  · rw [jarvisMarchLowerHull_eq_map h0]
    exact sublist_map_of_strictMono_indices (0, 0) pts (jarvisIdxChain pts 0 h0)
      (jarvisIdxChain_forall_lt pts 0 h0) (jarvisIdxChain_isChain_lt pts 0 h0)
  · have hlen0 : pts.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hlen0, jarvisMarchLowerHull_nil]

/-- Every vertex in `jarvisMarchLowerHull pts` is an element of `pts`. -/
theorem mem_of_mem_jarvisMarchLowerHull {pts : List (ℝ × ℝ)} {pt : ℝ × ℝ}
    (hpt : pt ∈ jarvisMarchLowerHull pts) : pt ∈ pts :=
  (jarvisMarchLowerHull_sublist pts).mem hpt

/-- When `pts` is presorted with strictly increasing first coordinates, so is
`jarvisMarchLowerHull pts`. -/
theorem jarvisMarchLowerHull_isChain_fst_lt {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) :
    List.IsChain (fun p q ↦ p.1 < q.1) (jarvisMarchLowerHull pts) :=
  hchain.sublist (jarvisMarchLowerHull_sublist pts)

private lemma jarvisIdxChain_getElem_eq {pts : List (ℝ × ℝ)} (h0 : 0 < pts.length) (q : ℕ)
    (hq : q < (jarvisIdxChain pts 0 h0).length) :
    (jarvisMarchLowerHull pts)[q]'(by rw [jarvisMarchLowerHull_length h0]; exact hq) =
      pts[(jarvisIdxChain pts 0 h0)[q]]'(jarvisIdxChain_forall_lt pts 0 h0 _
        (List.getElem_mem _)) := by
  have hlt := jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem hq)
  have hmap := jarvisMarchLowerHull_eq_map h0
  simp only [hmap, List.getElem_map, List.getElem?_eq_getElem hlt, Option.getD_some]

/-- Strictly increasing secant slopes along `jarvisMarchLowerHull pts` (convexity of the lower
hull chain). -/
theorem jarvisMarchLowerHull_secantSlope_strictMono {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {q : ℕ}
    (hq : q + 2 < (jarvisMarchLowerHull pts).length) :
    secantSlope (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] <
      secantSlope (jarvisMarchLowerHull pts)[q + 1] (jarvisMarchLowerHull pts)[q + 2] := by
  have h0 : 0 < pts.length := by
    by_contra hle
    have hlen0 : pts.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp hlen0, jarvisMarchLowerHull_nil] at hq
    simp at hq
  set idxs := jarvisIdxChain pts 0 h0
  have hq_idx : q + 2 < idxs.length := by rwa [← jarvisMarchLowerHull_length h0]
  have hstep : List.IsChain
      (fun a b ↦ ∃ ha : a + 1 < pts.length, b = (jarvisNextIdx pts a ha).1) idxs :=
    jarvisIdxChain_isChain_step pts 0 h0
  obtain ⟨ha0, hb0⟩ := isChain_getElem_rel hstep q (by omega)
  obtain ⟨ha1, hb1⟩ := isChain_getElem_rel hstep (q + 1) (by omega)
  have hq0_lt : idxs[q] < pts.length := jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
  have hq1_lt : idxs[q + 1] < pts.length :=
    jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
  have hq2_lt : idxs[q + 2] < pts.length :=
    jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
  have hidx01 : idxs[q] < idxs[q + 1] := by
    rw [hb0]; exact (jarvisNextIdx_props pts _ ha0).1
  have hidx12 : idxs[q + 1] < idxs[q + 2] := by
    rw [hb1]; exact (jarvisNextIdx_props pts _ ha1).1
  have hx01 : pts[idxs[q]].1 < pts[idxs[q + 1]].1 :=
    isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
      hchain hidx01 hq1_lt
  have hx12 : pts[idxs[q + 1]].1 < pts[idxs[q + 2]].1 :=
    isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
      hchain hidx12 hq2_lt
  have hstrict : secantSlope pts[idxs[q]] pts[idxs[q + 1]] <
      secantSlope pts[idxs[q]] pts[idxs[q + 2]] := by
    have hlt_r : (jarvisNextIdx pts idxs[q] ha0).1 < idxs[q + 2] := by rw [← hb0]; exact hidx12
    have hm := (jarvisNextIdx_props pts idxs[q] ha0).2.2.2 idxs[q + 2] hq2_lt hlt_r
    have hnext_eq : (jarvisNextIdx pts idxs[q] ha0).1 = idxs[q + 1] := hb0.symm
    simpa only [hnext_eq] using hm
  have h3 := (secantSlope_lt_iff_three_chord hx01 hx12).mp hstrict
  rw [jarvisIdxChain_getElem_eq h0 q (by change q < idxs.length; omega),
    jarvisIdxChain_getElem_eq h0 (q + 1) (by change q + 1 < idxs.length; omega),
    jarvisIdxChain_getElem_eq h0 (q + 2) (by change q + 2 < idxs.length; omega)]
  exact h3

/-- Nondecreasing secant slopes along `jarvisMarchLowerHull pts`. -/
theorem jarvisMarchLowerHull_secantSlope_mono {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {a b : ℕ} (hab : a ≤ b)
    (hb : b + 1 < (jarvisMarchLowerHull pts).length) :
    secantSlope (jarvisMarchLowerHull pts)[a] (jarvisMarchLowerHull pts)[a + 1] ≤
      secantSlope (jarvisMarchLowerHull pts)[b] (jarvisMarchLowerHull pts)[b + 1] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    have hstep := (jarvisMarchLowerHull_secantSlope_strictMono hchain (q := a + d) (by omega)).le
    exact (ih (by omega) (by omega)).trans (by simpa [Nat.add_assoc] using hstep)

private lemma secantEval_le_of_hull_right {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {q a : ℕ} (hq : q ≤ a)
    (ha : a + 1 < (jarvisMarchLowerHull pts).length) :
    secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
      (jarvisMarchLowerHull pts)[a + 1].1 ≤ (jarvisMarchLowerHull pts)[a + 1].2 := by
  generalize hd : a - q = d
  induction d generalizing a with
  | zero =>
    have haq : a = q := by omega
    subst haq
    have hne : (jarvisMarchLowerHull pts)[a].1 ≠ (jarvisMarchLowerHull pts)[a + 1].1 :=
      (isChain_getElem_rel (jarvisMarchLowerHull_isChain_fst_lt hchain) a ha).ne
    rw [secantEval_snd hne]
  | succ d ih =>
    have hc_hull := jarvisMarchLowerHull_isChain_fst_lt hchain
    have ha_ge : q + d + 1 = a := by omega
    let a' := a - 1
    have ha'_eq : a' + 1 = a := by omega
    have ha' : a' + 1 < (jarvisMarchLowerHull pts).length := by omega
    have ih' := ih (a := a') (by omega) ha' (by omega)
    have hmono := jarvisMarchLowerHull_secantSlope_mono hchain (a := q) (b := a)
      hq ha
    have hdx : 0 < (jarvisMarchLowerHull pts)[a + 1].1 -
        (jarvisMarchLowerHull pts)[a].1 :=
      sub_pos.mpr (isChain_getElem_rel hc_hull a ha)
    have hmul :
        secantSlope (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] *
          ((jarvisMarchLowerHull pts)[a + 1].1 -
            (jarvisMarchLowerHull pts)[a].1) ≤
          ((jarvisMarchLowerHull pts)[a + 1].2 -
            (jarvisMarchLowerHull pts)[a].2) := by
      have hm := mul_le_mul_of_nonneg_right hmono hdx.le
      have hdiv : secantSlope (jarvisMarchLowerHull pts)[a]
          (jarvisMarchLowerHull pts)[a + 1] *
          ((jarvisMarchLowerHull pts)[a + 1].1 -
            (jarvisMarchLowerHull pts)[a].1) =
          (jarvisMarchLowerHull pts)[a + 1].2 -
            (jarvisMarchLowerHull pts)[a].2 := by
        rw [secantSlope_apply, div_mul_cancel₀ _ hdx.ne']
      linarith
    have ha_eq : (jarvisMarchLowerHull pts)[a' + 1]'(ha') =
        (jarvisMarchLowerHull pts)[a]'(by omega) := by
      congr 1
    rw [ha_eq, secantEval_eq_add_secantSlope_mul] at ih'
    rw [secantEval_eq_add_secantSlope_mul]
    linarith

private lemma secantEval_le_of_hull_left {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {a q : ℕ} (haq : a ≤ q)
    (hq : q + 1 < (jarvisMarchLowerHull pts).length) :
    secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
      (jarvisMarchLowerHull pts)[a].1 ≤ (jarvisMarchLowerHull pts)[a].2 := by
  generalize hd : q - a = d
  induction d generalizing a with
  | zero =>
    have haq_eq : a = q := by omega
    subst haq_eq
    simp
  | succ d ih =>
    have hc_hull := jarvisMarchLowerHull_isChain_fst_lt hchain
    have ih' := ih (a := a + 1) (by omega) (by omega)
    have hmono := jarvisMarchLowerHull_secantSlope_mono hchain (a := a) (b := q)
      haq hq
    have hdx : 0 < (jarvisMarchLowerHull pts)[a + 1].1 - (jarvisMarchLowerHull pts)[a].1 :=
      sub_pos.mpr (isChain_getElem_rel hc_hull a (by omega))
    have hmul :
        (jarvisMarchLowerHull pts)[a + 1].2 - (jarvisMarchLowerHull pts)[a].2 ≤
          secantSlope (jarvisMarchLowerHull pts)[q]
            (jarvisMarchLowerHull pts)[q + 1] *
            ((jarvisMarchLowerHull pts)[a + 1].1 - (jarvisMarchLowerHull pts)[a].1) := by
      have hm := mul_le_mul_of_nonneg_right hmono hdx.le
      have hdiv : secantSlope (jarvisMarchLowerHull pts)[a] (jarvisMarchLowerHull pts)[a + 1] *
          ((jarvisMarchLowerHull pts)[a + 1].1 - (jarvisMarchLowerHull pts)[a].1) =
          (jarvisMarchLowerHull pts)[a + 1].2 - (jarvisMarchLowerHull pts)[a].2 := by
        rw [secantSlope_apply, div_mul_cancel₀ _ hdx.ne']
      linarith
    rw [secantEval_eq_add_secantSlope_mul] at ih' ⊢
    linarith

/-- Global supporting-edge property for Algorithm 3: every consecutive edge `(h_q, h_{q+1})`
produced by `jarvisMarchLowerHull pts` is a lower-hull edge of `{pt | pt ∈ pts}`, and in
particular `secantEval h_q h_{q+1} pt.1 ≤ pt.2` holds for EVERY `pt ∈ pts` (both to the left and
to the right of `h_q`). -/
theorem jarvisMarchLowerHull_isLowerHullEdge {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {q : ℕ}
    (hq : q + 1 < (jarvisMarchLowerHull pts).length) :
    IsLowerHullEdge {pt : ℝ × ℝ | pt ∈ pts}
      (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] := by
  have hc_hull := jarvisMarchLowerHull_isChain_fst_lt hchain
  have hlt_x : (jarvisMarchLowerHull pts)[q].1 < (jarvisMarchLowerHull pts)[q + 1].1 :=
    isChain_getElem_rel hc_hull q hq
  refine ⟨hlt_x, segment_subset_convexHull
    (mem_of_mem_jarvisMarchLowerHull (List.getElem_mem _))
    (mem_of_mem_jarvisMarchLowerHull (List.getElem_mem _)), fun pt hpt ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hpt
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hpt
  have h0 : 0 < pts.length := by omega
  set idxs := jarvisIdxChain pts 0 h0
  have hq_idx : q + 1 < idxs.length := by rwa [← jarvisMarchLowerHull_length h0]
  have hstep : List.IsChain
      (fun a b ↦ ∃ ha : a + 1 < pts.length, b = (jarvisNextIdx pts a ha).1) idxs :=
    jarvisIdxChain_isChain_step pts 0 h0
  have hhead : idxs[0]'(by omega) = 0 := by
    rw [← List.head_eq_getElem (jarvisIdxChain_ne_nil pts 0 h0)]
    exact jarvisIdxChain_head pts 0 h0
  have hmono_idx := jarvisIdxChain_isChain_lt pts 0 h0
  by_cases hr_lt : r < idxs[q]
  · have hex : ∃ a : ℕ, ∃ ha : a < q, idxs[a] ≤ r ∧ r < idxs[a + 1] := by
      let S : Finset ℕ := (Finset.range (q + 1)).filter (fun a ↦ idxs[a]! ≤ r)
      have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [getElem!_pos idxs 0 (by omega), hhead]; omega⟩⟩
      let a := S.max' hS_ne
      have ha_mem := Finset.max'_mem S hS_ne
      have ha_range : a < q + 1 := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
      have ha_le : idxs[a] ≤ r := by
        have h := (Finset.mem_filter.mp ha_mem).2
        rwa [getElem!_pos idxs a (by omega)] at h
      have ha_lt_q : a < q := by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.mp ha_range) fun heq ↦ ?_
        have heq_idx : idxs[a] = idxs[q] := by simp [heq]
        omega
      have ha1_gt : r < idxs[a + 1] := by
        by_contra hle
        have hmem1 : a + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
            rw [getElem!_pos idxs (a + 1) (by omega)]; exact Nat.not_lt.mp hle⟩
        have := Finset.le_max' S (a + 1) hmem1
        omega
      exact ⟨a, ha_lt_q, ha_le, ha1_gt⟩
    obtain ⟨a, ha_lt_q, ha_le, ha1_gt⟩ := hex
    obtain ⟨hstep_a, hnext_a⟩ := isChain_getElem_rel hstep a (by omega)
    have hidx_a_lt : idxs[a] < pts.length :=
      jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
    have hidx_a1_lt : idxs[a + 1] < pts.length :=
      jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
    have hslope_le : secantSlope (jarvisMarchLowerHull pts)[a] (jarvisMarchLowerHull pts)[a + 1] ≤
        secantSlope (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] :=
      jarvisMarchLowerHull_secantSlope_mono hchain ha_lt_q.le hq
    have ha1_le_hull := secantEval_le_of_hull_left hchain (a := a + 1) (by omega) hq
    rcases eq_or_lt_of_le ha_le with heq_r | hlt_r
    · have hpt_eq : pts[r] = (jarvisMarchLowerHull pts)[a] := by
        rw [jarvisIdxChain_getElem_eq h0 a (by change a < idxs.length; omega)]
        congr 1; exact heq_r.symm
      change secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
        pts[r].1 ≤ pts[r].2
      rw [hpt_eq]
      exact secantEval_le_of_hull_left hchain ha_lt_q.le hq
    · have hmin : secantSlope pts[idxs[a]] pts[idxs[a + 1]] ≤
          secantSlope pts[idxs[a]] pts[r] := by
        have hm := (jarvisNextIdx_props pts idxs[a] hstep_a).2.2.1 r hr hlt_r
        have heq_s : (jarvisNextIdx pts idxs[a] hstep_a).1 = idxs[a + 1] := hnext_a.symm
        simpa only [heq_s] using hm
      have hxa_r : pts[idxs[a]].1 < pts[r].1 :=
        isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
          hchain hlt_r hr
      have hxr_a1 : pts[r].1 < pts[idxs[a + 1]].1 :=
        isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
          hchain ha1_gt hidx_a1_lt
      have hslope_ra1 : secantSlope pts[r] pts[idxs[a + 1]] ≤
          secantSlope (jarvisMarchLowerHull pts)[a] (jarvisMarchLowerHull pts)[a + 1] := by
        rw [jarvisIdxChain_getElem_eq h0 a (by change a < idxs.length; omega),
          jarvisIdxChain_getElem_eq h0 (a + 1) (by change a + 1 < idxs.length; omega)]
        have h1 : 0 < pts[r].1 - pts[idxs[a]].1 := sub_pos.mpr hxa_r
        have h2 : 0 < pts[idxs[a + 1]].1 - pts[r].1 := sub_pos.mpr hxr_a1
        have h3 : 0 < pts[idxs[a + 1]].1 - pts[idxs[a]].1 := sub_pos.mpr (hxa_r.trans hxr_a1)
        rw [secantSlope_apply, secantSlope_apply, div_le_div_iff₀ h2 h3]
        rw [secantSlope_apply, secantSlope_apply, div_le_div_iff₀ h3 h1] at hmin
        nlinarith
      have hslope_rq : secantSlope pts[r] pts[idxs[a + 1]] ≤
          secantSlope (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] :=
        hslope_ra1.trans hslope_le
      have hdx : 0 < pts[idxs[a + 1]].1 - pts[r].1 := sub_pos.mpr hxr_a1
      have hmul := mul_le_mul_of_nonneg_right hslope_rq hdx.le
      have hdiv : secantSlope pts[r] pts[idxs[a + 1]] * (pts[idxs[a + 1]].1 - pts[r].1) =
          pts[idxs[a + 1]].2 - pts[r].2 := by
        rw [secantSlope_apply, div_mul_cancel₀ _ hdx.ne']
      rw [hdiv] at hmul
      rw [jarvisIdxChain_getElem_eq h0 (a + 1) (by change a + 1 < idxs.length; omega),
        secantEval_eq_add_secantSlope_mul] at ha1_le_hull
      change secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
        pts[r].1 ≤ pts[r].2
      rw [secantEval_eq_add_secantSlope_mul]
      linarith
  · have hq_le_r : idxs[q] ≤ r := Nat.not_lt.mp hr_lt
    rcases eq_or_lt_of_le hq_le_r with heq_r | hlt_r
    · have hpt_eq : pts[r] = (jarvisMarchLowerHull pts)[q] := by
        rw [jarvisIdxChain_getElem_eq h0 q (by change q < idxs.length; omega)]
        congr 1; exact heq_r.symm
      change secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
        pts[r].1 ≤ pts[r].2
      rw [hpt_eq, secantEval_fst]
    · obtain ⟨hstep_q, hnext_q⟩ := isChain_getElem_rel hstep q hq_idx
      have hslope_qr : secantSlope pts[idxs[q]] pts[idxs[q + 1]] ≤
          secantSlope pts[idxs[q]] pts[r] := by
        have hm := (jarvisNextIdx_props pts idxs[q] hstep_q).2.2.1 r hr hlt_r
        have heq_s : (jarvisNextIdx pts idxs[q] hstep_q).1 = idxs[q + 1] := hnext_q.symm
        simpa only [heq_s] using hm
      have hxq : pts[idxs[q]].1 < pts[r].1 :=
        isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
          hchain hlt_r hr
      have hdx : 0 < pts[r].1 - pts[idxs[q]].1 := sub_pos.mpr hxq
      have hmul := mul_le_mul_of_nonneg_right hslope_qr hdx.le
      have hdiv : secantSlope pts[idxs[q]] pts[r] * (pts[r].1 - pts[idxs[q]].1) =
          pts[r].2 - pts[idxs[q]].2 := by
        rw [secantSlope_apply, div_mul_cancel₀ _ hdx.ne']
      rw [hdiv] at hmul
      change secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1]
        pts[r].1 ≤ pts[r].2
      rw [jarvisIdxChain_getElem_eq h0 q (by change q < idxs.length; omega),
        jarvisIdxChain_getElem_eq h0 (q + 1) (by change q + 1 < idxs.length; omega),
        secantEval_eq_add_secantSlope_mul]
      linarith

/-- Global lower-hull supporting inequality for Algorithm 3: every consecutive edge `(h_q, h_{q+1})`
of `jarvisMarchLowerHull pts` satisfies `secantEval h_q h_{q+1} pt.1 ≤ pt.2` for all `pt ∈ pts`.
-/
theorem secantEval_jarvisMarchLowerHull_le {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) {q : ℕ}
    (hq : q + 1 < (jarvisMarchLowerHull pts).length) {pt : ℝ × ℝ} (hpt : pt ∈ pts) :
    secantEval (jarvisMarchLowerHull pts)[q] (jarvisMarchLowerHull pts)[q + 1] pt.1 ≤ pt.2 :=
  (jarvisMarchLowerHull_isLowerHullEdge hchain hq).2.2 pt hpt

private lemma exists_hull_snd_le_at_index {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts) (h2 : 2 ≤ pts.length)
    {r : ℕ} (hr : r < pts.length) (hnot : pts[r] ∉ jarvisMarchLowerHull pts)
    (hstrict : ∀ q : ℕ, (hq : q < (jarvisMarchLowerHull pts).length) →
      pts[r].2 < (jarvisMarchLowerHull pts)[q].2) : False := by
  have h0 : 0 < pts.length := by omega
  set idxs := jarvisIdxChain pts 0 h0
  have hlen_pos : 0 < idxs.length := List.length_pos_iff.mpr (jarvisIdxChain_ne_nil pts 0 h0)
  have hhead : idxs[0]'hlen_pos = 0 := by
    rw [← List.head_eq_getElem (jarvisIdxChain_ne_nil pts 0 h0)]
    exact jarvisIdxChain_head pts 0 h0
  have hlast : idxs[idxs.length - 1]'(by omega) = pts.length - 1 := by
    rw [← List.getLast_eq_getElem (jarvisIdxChain_ne_nil pts 0 h0)]
    exact jarvisIdxChain_getLast pts 0 h0
  have hnot_idx : r ∉ idxs := by
    intro hmem_idx
    obtain ⟨q, hq, hqr⟩ := List.getElem_of_mem hmem_idx
    have hq_hull := jarvisIdxChain_getElem_eq h0 q hq
    have hpts_eq : pts[(jarvisIdxChain pts 0 h0)[q]]'(jarvisIdxChain_forall_lt pts 0 h0 _
        (List.getElem_mem _)) = pts[r]'hr := by
      congr 1
    exact hnot (hq_hull.trans hpts_eq ▸ List.getElem_mem _)
  have hr_pos : 0 < r := by
    by_contra hle; have hr0 : r = 0 := by omega
    subst hr0; exact hnot_idx (hhead ▸ List.getElem_mem _)
  have hr_lt_last : r < pts.length - 1 := by
    by_contra hle; have hrl : r = pts.length - 1 := by omega
    subst hrl; exact hnot_idx (hlast ▸ List.getElem_mem _)
  let S : Finset ℕ := (Finset.range idxs.length).filter (fun a ↦ idxs[a]! < r)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen_pos, by
    rw [getElem!_pos idxs 0 hlen_pos, hhead]; omega⟩⟩
  let a := S.max' hS_ne
  have ha_mem := Finset.max'_mem S hS_ne
  have ha_len : a < idxs.length := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
  have ha_lt_r : idxs[a] < r := by
    have h := (Finset.mem_filter.mp ha_mem).2
    rwa [getElem!_pos idxs a ha_len] at h
  have ha1_len : a + 1 < idxs.length := by
    by_contra hge
    have ha_last : a = idxs.length - 1 := by omega
    have hlast_eq : idxs[a] = pts.length - 1 := by simpa [ha_last] using hlast
    omega
  have ha1_gt_r : r < idxs[a + 1] := by
    by_contra hle
    have hle' : idxs[a + 1] ≤ r := Nat.not_lt.mp hle
    rcases eq_or_lt_of_le hle' with heq | hlt
    · exact hnot_idx (heq ▸ List.getElem_mem _)
    · have hmem1 : a + 1 ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha1_len, by
          rw [getElem!_pos idxs (a + 1) ha1_len]; exact hlt⟩
      have := Finset.le_max' S (a + 1) hmem1; omega
  have ha_hull_len : a + 1 < (jarvisMarchLowerHull pts).length := by
    rwa [jarvisMarchLowerHull_length h0]
  have hle_edge := secantEval_jarvisMarchLowerHull_le hchain ha_hull_len (List.getElem_mem hr)
  have hidx_a_lt : idxs[a] < pts.length := jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
  have hidx_a1_lt : idxs[a + 1] < pts.length :=
    jarvisIdxChain_forall_lt pts 0 h0 _ (List.getElem_mem _)
  have hha : (jarvisMarchLowerHull pts)[a] = pts[idxs[a]] :=
    jarvisIdxChain_getElem_eq h0 a (by omega)
  have hha1 : (jarvisMarchLowerHull pts)[a + 1] = pts[idxs[a + 1]] :=
    jarvisIdxChain_getElem_eq h0 (a + 1) ha1_len
  have hlt_ya : pts[r].2 < pts[idxs[a]].2 := by
    rw [← hha]; exact hstrict a (by omega)
  have hlt_ya1 : pts[r].2 < pts[idxs[a + 1]].2 := by
    rw [← hha1]; exact hstrict (a + 1) ha_hull_len
  have hxa : pts[idxs[a]].1 < pts[r].1 :=
    isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
      hchain ha_lt_r hr
  have hxa1 : pts[r].1 < pts[idxs[a + 1]].1 :=
    isChain_strict_lt_of_lt (R := fun p q : ℝ × ℝ ↦ p.1 < q.1) (fun h1 h2 ↦ lt_trans h1 h2)
      hchain ha1_gt_r hidx_a1_lt
  rw [hha, hha1, secantEval_eq_add_secantSlope_mul, secantSlope_apply] at hle_edge
  have hdx : 0 < pts[idxs[a + 1]].1 - pts[idxs[a]].1 := sub_pos.mpr (hxa.trans hxa1)
  have hm := mul_le_mul_of_nonneg_right hle_edge hdx.le
  have hdiv : ((pts[idxs[a + 1]].2 - pts[idxs[a]].2) / (pts[idxs[a + 1]].1 - pts[idxs[a]].1)) *
      (pts[r].1 - pts[idxs[a]].1) * (pts[idxs[a + 1]].1 - pts[idxs[a]].1) =
      (pts[idxs[a + 1]].2 - pts[idxs[a]].2) * (pts[r].1 - pts[idxs[a]].1) := by
    field_simp [hdx.ne']
  have hmul : pts[idxs[a]].2 * (pts[idxs[a + 1]].1 - pts[idxs[a]].1) +
      (pts[idxs[a + 1]].2 - pts[idxs[a]].2) * (pts[r].1 - pts[idxs[a]].1) ≤
      pts[r].2 * (pts[idxs[a + 1]].1 - pts[idxs[a]].1) := by
    nlinarith
  have h1 : 0 < pts[idxs[a + 1]].1 - pts[r].1 := sub_pos.mpr hxa1
  have h2 : 0 < pts[r].1 - pts[idxs[a]].1 := sub_pos.mpr hxa
  nlinarith

/-- Minimum-ordinate vertex property (`arXiv.tex`, line 326): if a vertex `p_min ∈ pts` strictly
minimizes the second coordinate (`p_min.2 < pt.2` for all `pt ∈ pts` with `pt ≠ p_min`), then
`p_min` belongs to `jarvisMarchLowerHull pts`. -/
theorem mem_jarvisMarchLowerHull_of_forall_snd_lt {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts)
    (h2 : 2 ≤ pts.length) {p_min : ℝ × ℝ} (hmem : p_min ∈ pts)
    (hmin : ∀ pt ∈ pts, pt ≠ p_min → p_min.2 < pt.2) :
    p_min ∈ jarvisMarchLowerHull pts := by
  by_contra hnot
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
  refine exists_hull_snd_le_at_index hchain h2 hr hnot fun q hq ↦ ?_
  have hq_mem : (jarvisMarchLowerHull pts)[q] ∈ pts :=
    mem_of_mem_jarvisMarchLowerHull (List.getElem_mem hq)
  have hne : (jarvisMarchLowerHull pts)[q] ≠ pts[r] :=
    fun heq ↦ hnot (heq ▸ List.getElem_mem hq)
  exact hmin _ hq_mem hne

/-- Whenever `p_min ∈ pts` attains the minimum second coordinate across `pts`, some vertex of
`jarvisMarchLowerHull pts` also attains `p_min.2`. -/
theorem exists_mem_jarvisMarchLowerHull_snd_eq_of_forall_snd_le {pts : List (ℝ × ℝ)}
    (hchain : List.IsChain (fun p q ↦ p.1 < q.1) pts)
    (h2 : 2 ≤ pts.length) {p_min : ℝ × ℝ} (hmem : p_min ∈ pts)
    (hmin : ∀ pt ∈ pts, p_min.2 ≤ pt.2) :
    ∃ h ∈ jarvisMarchLowerHull pts, h.2 = p_min.2 := by
  by_cases hmem_hull : p_min ∈ jarvisMarchLowerHull pts
  · exact ⟨p_min, hmem_hull, rfl⟩
  · by_contra! hne
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hmem
    refine exists_hull_snd_le_at_index hchain h2 hr hmem_hull fun q hq ↦ ?_
    have hle := hmin _ (mem_of_mem_jarvisMarchLowerHull (List.getElem_mem hq))
    exact lt_of_le_of_ne hle (Ne.symm (hne _ (List.getElem_mem hq)))

end Papers.arxiv_2205_03370
