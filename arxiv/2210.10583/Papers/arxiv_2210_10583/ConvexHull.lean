module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iiro Kumpulainen, Nikolaj Tatti, "Dense
   subgraphs induced by edge labels", arXiv:2210.10583, https://arxiv.org/abs/2210.10583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower-Right Convex Hull Geometry for `GreedyOr` (`arXiv:2210.10583`)

This module formalizes the geometric definitions, optimality theorem, and binary-search lemmas
of Section 4 (*Finding dense disjunctive-induced graphs*, `main.tex:458-561`) of Kumpulainen and
Tatti, *Dense subgraphs induced by edge labels* (`arXiv:2210.10583`).

## Main definitions

* `Dominates`, `OnOrAboveSegment`, `IsLowerRightConvexHull`: Definition 1 (`main.tex:458`),
  defining the lower-right convex hull `hull(X)` of a finite planar point set `X`.
* `IsLowerRightChain`, `lowerRightHullList`, `lowerRightHull`: strictly-convex lower-right
  chain predicate and explicit monotone-chain construction of `hull(X)`.
* `invSlope`, `hullBias`: Definition 2 (`main.tex:518`), defining the inverse slope
  `s(p, q) = (m_q - m_p) / (n_q - n_p)` and bias `b(p, q) = (m_q n_p - m_p n_q) / (n_q - n_p)`.

## Main results

* `isLowerRightConvexHull_lowerRightHull`, `IsLowerRightConvexHull.unique`: existence and
  uniqueness of `hull(X)` for every finite planar point set `X`.
* `optimal_on_convex_hull`, `optimal_on_convex_hull_general`: Theorem 4
  (`thr:optimal_on_convex_hull`, `main.tex:475`), proving that maximizing `(m + m_i) / (n + n_i)`
  over `X` equals maximizing over `hull(X)`.
* `invSlope_anti`, `hullBias_anti`, `bound_decreasing`, `bound_decreasing_of_consecutive`:
  Lemma 1 (`bound_decreasing`, `main.tex:524`).
* `hull_density_le_iff_le_bound`, `optimal_hull_point_bounds`, `isOptimal_of_hull_bounds`:
  Lemma 2 (`main.tex:548`) and the converse unimodality theorem enabling `O(log |H|)` binary
  search on `hull(X)`.
-/

public section

namespace Papers.arxiv_2210_10583

/-! ### Definition 1: Lower-Right Convex Hull -/

/-- Point `r` dominates point `q` in the lower-right sense when `r ≠ q`, `x_q ≤ x_r`, and
`y_r ≤ y_q`. -/
@[expose] def Dominates (r q : ℝ × ℝ) : Prop :=
  r ≠ q ∧ q.1 ≤ r.1 ∧ r.2 ≤ q.2

/-- Point `q` lies strictly between `p` and `r` in `x`-coordinate and on or above the line
segment joining `p` and `r`. -/
@[expose] def OnOrAboveSegment (p q r : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∧ q.1 < r.1 ∧ (r.2 - p.2) * (q.1 - p.1) ≤ (q.2 - p.2) * (r.1 - p.1)

/-- Oriented twice-area determinant `(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)`.
Strictly positive iff `p → q → r` makes a strict counter-clockwise (left) turn. -/
@[expose] def cross2D (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- Coordinate formula for the oriented twice-area determinant `cross2D`. -/
theorem cross2D_eq_det (p q r : ℝ × ℝ) :
    cross2D p q r = (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) := rfl

/-- **Definition 1 (`main.tex:458`)**: `H` is a lower-right convex hull of `X` when `H ⊆ X`
and a point `q ∈ X` fails to belong to `H` iff either some `r ∈ H` dominates `q` or `q` lies
on or above the segment joining some `p, r ∈ H`. -/
@[expose] def IsLowerRightConvexHull (X H : Finset (ℝ × ℝ)) : Prop :=
  H ⊆ X ∧ ∀ q ∈ X, q ∉ H ↔
    (∃ r ∈ H, Dominates r q) ∨ (∃ p ∈ H, ∃ r ∈ H, OnOrAboveSegment p q r)

/-- A list of planar points forms a strictly-convex lower-right chain when `x`-coordinates and
`y`-coordinates are strictly increasing and every consecutive triple turns strictly left
(`cross2D > 0`). -/
@[expose] def IsLowerRightChain (L : List (ℝ × ℝ)) : Prop :=
  L.Pairwise (fun p q ↦ p.1 < q.1 ∧ p.2 < q.2) ∧
  ∀ i (hi : i + 2 < L.length), 0 < cross2D L[i] L[i + 1] L[i + 2]

/-- Strictly-convex turn condition extends to all triples `i < j < k` in a lower-right chain. -/
theorem IsLowerRightChain.cross2D_pos {L : List (ℝ × ℝ)} (hL : IsLowerRightChain L)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < L.length) :
    0 < cross2D L[i] L[j] L[k] := by
  have hxy : ∀ a b (hab : a < b) (hb : b < L.length),
      (L[a]'(lt_trans hab hb)).1 < L[b].1 ∧ (L[a]'(lt_trans hab hb)).2 < L[b].2 :=
    fun a b hab hb ↦ List.pairwise_iff_getElem.mp hL.1 a b (lt_trans hab hb) hb hab
  have hslope_step : ∀ a (ha : a + 2 < L.length),
      (L[a + 1].2 - L[a].2) / (L[a + 1].1 - L[a].1) <
      (L[a + 2].2 - L[a + 1].2) / (L[a + 2].1 - L[a + 1].1) := by
    intro a ha
    have h1 := hxy a (a + 1) (by omega) (by omega)
    have h2 := hxy (a + 1) (a + 2) (by omega) ha
    have hc := hL.2 a ha
    unfold cross2D at hc
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hslope_mono : ∀ a b (hab : a < b) (hb : b + 1 < L.length),
      (L[a + 1].2 - L[a].2) / (L[a + 1].1 - L[a].1) <
      (L[b + 1].2 - L[b].2) / (L[b + 1].1 - L[b].1) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ m ih =>
      intro hm
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact hslope_step a hm
      · exact lt_trans (ih hlt (by omega)) (hslope_step m hm)
  have hchord_le : ∀ a b (hab : a < b) (hb : b < L.length),
      (L[b].2 - (L[a]'(lt_trans hab hb)).2) / (L[b].1 - (L[a]'(lt_trans hab hb)).1) ≤
      (L[b].2 - (L[b - 1]'(by omega)).2) / (L[b].1 - (L[b - 1]'(by omega)).1) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      simp only [Nat.add_sub_cancel]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact le_rfl
      · have hih := ih hlt (by omega)
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m - 1 + 2 = m + 1 := by omega
        have hstep := hslope_step (m - 1) (by omega)
        have hstep' : (L[m].2 - (L[m - 1]'(by omega)).2) /
              (L[m].1 - (L[m - 1]'(by omega)).1) <
            (L[m + 1].2 - L[m].2) / (L[m + 1].1 - L[m].1) := by
          simpa only [hm1, hm2] using hstep
        have hlt_slope : (L[m].2 - (L[a]'(by omega)).2) / (L[m].1 - (L[a]'(by omega)).1) <
            (L[m + 1].2 - L[m].2) / (L[m + 1].1 - L[m].1) := lt_of_le_of_lt hih hstep'
        have hxa := (hxy a m hlt (by omega)).1
        have hxm := (hxy m (m + 1) (by omega) hb).1
        rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hlt_slope
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
  have hchord_ge : ∀ a b (hab : a < b) (hb : b < L.length),
      ((L[a + 1]'(by omega)).2 - (L[a]'(lt_trans hab hb)).2) /
        ((L[a + 1]'(by omega)).1 - (L[a]'(lt_trans hab hb)).1) ≤
      (L[b].2 - (L[a]'(lt_trans hab hb)).2) / (L[b].1 - (L[a]'(lt_trans hab hb)).1) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
      · exact le_rfl
      · have hih := ih hlt (by omega)
        have hstep : ((L[a + 1]'(by omega)).2 - (L[a]'(by omega)).2) /
              ((L[a + 1]'(by omega)).1 - (L[a]'(by omega)).1) <
            (L[m + 1].2 - L[m].2) / (L[m + 1].1 - L[m].1) := hslope_mono a m hlt hb
        have hxa := (hxy a m hlt (by omega)).1
        have hxm := (hxy m (m + 1) (by omega) hb).1
        have hxa1 := (hxy a (a + 1) (by omega) (by omega)).1
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at hih ⊢
        rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hstep
        nlinarith
  have h1 := hchord_le i j hij (lt_trans hjk hk)
  have h2 := hchord_ge j k hjk hk
  have hjm : j - 1 + 1 = j := by omega
  have hjm2 : j - 1 + 2 = j + 1 := by omega
  have hmid : (L[j].2 - (L[j - 1]'(by omega)).2) / (L[j].1 - (L[j - 1]'(by omega)).1) <
      ((L[j + 1]'(by omega)).2 - L[j].2) / ((L[j + 1]'(by omega)).1 - L[j].1) := by
    simpa only [hjm, hjm2] using hslope_step (j - 1) (by omega)
  have hlt : (L[j].2 - L[i].2) / (L[j].1 - L[i].1) <
      (L[k].2 - L[j].2) / (L[k].1 - L[j].1) := lt_of_le_of_lt h1 (lt_of_lt_of_le hmid h2)
  have hxij := (hxy i j hij (lt_trans hjk hk)).1
  have hxjk := (hxy j k hjk hk).1
  rw [div_lt_div_iff₀ (by linarith) (by linarith)] at hlt
  unfold cross2D
  nlinarith

/-- Any lower-right convex hull `H` has strictly increasing `y` whenever `x` increases. -/
theorem IsLowerRightConvexHull.y_lt_of_x_lt {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) {p q : ℝ × ℝ} (hp : p ∈ H) (hq : q ∈ H)
    (hx : p.1 < q.1) : p.2 < q.2 := by
  by_contra hle
  push Not at hle
  have hdom : Dominates q p := ⟨fun heq ↦ by rw [heq] at hx; exact lt_irrefl _ hx, le_of_lt hx, hle⟩
  exact ((hH.2 p (hH.1 hp)).mpr (Or.inl ⟨q, hq, hdom⟩)) hp

/-- Distinct points of a lower-right convex hull have distinct `x`-coordinates. -/
theorem IsLowerRightConvexHull.x_ne_of_ne {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) {p q : ℝ × ℝ} (hp : p ∈ H) (hq : q ∈ H)
    (hne : p ≠ q) : p.1 ≠ q.1 := by
  intro hx
  rcases le_total p.2 q.2 with hle | hle
  · exact ((hH.2 q (hH.1 hq)).mpr (Or.inl ⟨p, hp, ⟨hne, le_of_eq hx.symm, hle⟩⟩)) hq
  · exact ((hH.2 p (hH.1 hp)).mpr (Or.inl ⟨q, hq, ⟨hne.symm, le_of_eq hx, hle⟩⟩)) hp

/-- Three points of a lower-right convex hull with `p.1 < q.1 < r.1` satisfy `cross2D p q r > 0`. -/
theorem IsLowerRightConvexHull.cross2D_pos {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) {p q r : ℝ × ℝ} (hp : p ∈ H) (hq : q ∈ H) (hr : r ∈ H)
    (hpq : p.1 < q.1) (hqr : q.1 < r.1) : 0 < cross2D p q r := by
  by_contra hle
  push Not at hle
  unfold cross2D at hle
  exact ((hH.2 q (hH.1 hq)).mpr (Or.inr ⟨p, hp, r, hr, ⟨hpq, hqr, by linarith⟩⟩)) hq

/-- Every point `q ∈ H` of a lower-right convex hull uniquely strictly maximizes some positive
supporting linear functional `φ(x, y) = c * x - y` (`c > 0`) over all of `H`. -/
private lemma exists_strict_supporting_slope {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) {q : ℝ × ℝ} (hq : q ∈ H) :
    ∃ c : ℝ, 0 < c ∧ ∀ p ∈ H, p ≠ q → c * p.1 - p.2 < c * q.1 - q.2 := by
  classical
  let leftSet := H.filter (fun p ↦ p.1 < q.1)
  let rightSet := H.filter (fun p ↦ q.1 < p.1)
  have hslope_lt : ∀ p ∈ leftSet, ∀ r ∈ rightSet,
      (q.2 - p.2) / (q.1 - p.1) < (r.2 - q.2) / (r.1 - q.1) := by
    intro p hp r hr
    obtain ⟨hpH, hpx⟩ := Finset.mem_filter.mp hp
    obtain ⟨hrH, hrx⟩ := Finset.mem_filter.mp hr
    have hc := hH.cross2D_pos hpH hq hrH hpx hrx
    unfold cross2D at hc
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hleft_pos : ∀ p ∈ leftSet, 0 < (q.2 - p.2) / (q.1 - p.1) := by
    intro p hp
    obtain ⟨hpH, hpx⟩ := Finset.mem_filter.mp hp
    exact div_pos (by linarith [hH.y_lt_of_x_lt hpH hq hpx]) (by linarith)
  have hright_pos : ∀ r ∈ rightSet, 0 < (r.2 - q.2) / (r.1 - q.1) := by
    intro r hr
    obtain ⟨hrH, hrx⟩ := Finset.mem_filter.mp hr
    exact div_pos (by linarith [hH.y_lt_of_x_lt hq hrH hrx]) (by linarith)
  have hex_c : ∃ c : ℝ, 0 < c ∧
      (∀ p ∈ leftSet, (q.2 - p.2) / (q.1 - p.1) < c) ∧
      (∀ r ∈ rightSet, c < (r.2 - q.2) / (r.1 - q.1)) := by
    by_cases hl : leftSet.Nonempty <;> by_cases hr : rightSet.Nonempty
    · obtain ⟨p₀, hp₀, hp₀max⟩ := Finset.exists_max_image leftSet
        (fun p ↦ (q.2 - p.2) / (q.1 - p.1)) hl
      obtain ⟨r₀, hr₀, hr₀min⟩ := Finset.exists_min_image rightSet
        (fun r ↦ (r.2 - q.2) / (r.1 - q.1)) hr
      have hlt := hslope_lt p₀ hp₀ r₀ hr₀
      have hpos := hleft_pos p₀ hp₀
      refine ⟨((q.2 - p₀.2) / (q.1 - p₀.1) + (r₀.2 - q.2) / (r₀.1 - q.1)) / 2, by linarith,
        fun p hp ↦ lt_of_le_of_lt (hp₀max p hp) (by linarith),
        fun r hr' ↦ lt_of_lt_of_le (by linarith) (hr₀min r hr')⟩
    · obtain ⟨p₀, hp₀, hp₀max⟩ := Finset.exists_max_image leftSet
        (fun p ↦ (q.2 - p.2) / (q.1 - p.1)) hl
      have hpos := hleft_pos p₀ hp₀
      refine ⟨(q.2 - p₀.2) / (q.1 - p₀.1) + 1, by linarith,
        fun p hp ↦ lt_of_le_of_lt (hp₀max p hp) (by linarith),
        fun r hr' ↦ absurd ⟨r, hr'⟩ hr⟩
    · obtain ⟨r₀, hr₀, hr₀min⟩ := Finset.exists_min_image rightSet
        (fun r ↦ (r.2 - q.2) / (r.1 - q.1)) hr
      have hpos := hright_pos r₀ hr₀
      refine ⟨(r₀.2 - q.2) / (r₀.1 - q.1) / 2, by linarith,
        fun p hp ↦ absurd ⟨p, hp⟩ hl,
        fun r hr' ↦ lt_of_lt_of_le (by linarith) (hr₀min r hr')⟩
    · exact ⟨1, by linarith, fun p hp ↦ absurd ⟨p, hp⟩ hl, fun r hr' ↦ absurd ⟨r, hr'⟩ hr⟩
  obtain ⟨c, hc0, hcl, hcr⟩ := hex_c
  refine ⟨c, hc0, fun p hp hne ↦ ?_⟩
  rcases lt_or_gt_of_ne (hH.x_ne_of_ne hp hq hne) with hlt | hgt
  · have hslope := hcl p (Finset.mem_filter.mpr ⟨hp, hlt⟩)
    rw [div_lt_iff₀ (by linarith)] at hslope
    linarith
  · have hslope := hcr p (Finset.mem_filter.mpr ⟨hp, hgt⟩)
    rw [lt_div_iff₀ (by linarith)] at hslope
    linarith

/-- **Uniqueness of the lower-right convex hull**: any two lower-right convex hulls of the same
finite point set `X` are equal. -/
theorem IsLowerRightConvexHull.unique {X H₁ H₂ : Finset (ℝ × ℝ)}
    (h₁ : IsLowerRightConvexHull X H₁) (h₂ : IsLowerRightConvexHull X H₂) :
    H₁ = H₂ := by
  suffices hsub : ∀ {A B : Finset (ℝ × ℝ)},
      IsLowerRightConvexHull X A → IsLowerRightConvexHull X B → A ⊆ B from
    Finset.Subset.antisymm (hsub h₁ h₂) (hsub h₂ h₁)
  intro A B hA hB q hqA
  by_contra hqB
  obtain ⟨c, hc0, hstrict⟩ := exists_strict_supporting_slope hA hqA
  have hX_lt : ∀ z ∈ X, z ≠ q → c * z.1 - z.2 < c * q.1 - q.2 := by
    intro z hz hzq
    by_cases hzA : z ∈ A
    · exact hstrict z hzA hzq
    · rcases (hA.2 z hz).mp hzA with ⟨r, hrA, hdom⟩ | ⟨p, hpA, r, hrA, hseg⟩
      · have hrq : c * r.1 - r.2 ≤ c * q.1 - q.2 :=
          if heq : r = q then by rw [heq] else le_of_lt (hstrict r hrA heq)
        have hdom_strict : c * z.1 - z.2 < c * r.1 - r.2 := by
          rcases hdom with ⟨hrz, hzx, hzy⟩
          rcases eq_or_lt_of_le hzx with hxeq | hxlt
          · rcases eq_or_lt_of_le hzy with hyeq | hylt
            · exact absurd (Prod.ext hxeq.symm hyeq) hrz
            · nlinarith
          · nlinarith
        exact lt_of_lt_of_le hdom_strict hrq
      · rcases hseg with ⟨hpz, hzr, hcross⟩
        have hpr : p ≠ r := fun h ↦ by rw [h] at hpz; linarith
        have hφp : c * p.1 - p.2 ≤ c * q.1 - q.2 :=
          if h : p = q then by rw [h] else le_of_lt (hstrict p hpA h)
        have hφr : c * r.1 - r.2 ≤ c * q.1 - q.2 :=
          if h : r = q then by rw [h] else le_of_lt (hstrict r hrA h)
        have hstrict_one : c * p.1 - p.2 < c * q.1 - q.2 ∨ c * r.1 - r.2 < c * q.1 - q.2 := by
          by_cases hpq : p = q
          · exact Or.inr (hstrict r hrA (hpq ▸ hpr.symm))
          · exact Or.inl (hstrict p hpA hpq)
        have hcomb : (r.1 - p.1) * (c * z.1 - z.2) ≤
            (r.1 - z.1) * (c * p.1 - p.2) + (z.1 - p.1) * (c * r.1 - r.2) := by nlinarith
        have hcomb_lt : (r.1 - z.1) * (c * p.1 - p.2) + (z.1 - p.1) * (c * r.1 - r.2) <
            (r.1 - p.1) * (c * q.1 - q.2) := by
          rcases hstrict_one with hlt | hlt <;> nlinarith
        nlinarith
  rcases (hB.2 q (hA.1 hqA)).mp hqB with ⟨r, hrB, hdom⟩ | ⟨p, hpB, r, hrB, hseg⟩
  · have hlt := hX_lt r (hB.1 hrB) hdom.1
    rcases hdom with ⟨_, hqx, hqy⟩
    nlinarith
  · rcases hseg with ⟨hpq, hqr, hcross⟩
    have hltp := hX_lt p (hB.1 hpB) (fun h ↦ by rw [h] at hpq; exact lt_irrefl _ hpq)
    have hltr := hX_lt r (hB.1 hrB) (fun h ↦ by rw [h] at hqr; exact lt_irrefl _ hqr)
    have hcomb : (r.1 - p.1) * (c * q.1 - q.2) ≤
        (r.1 - q.1) * (c * p.1 - p.2) + (q.1 - p.1) * (c * r.1 - r.2) := by nlinarith
    nlinarith

/-! ### Explicit Monotone-Chain Construction of `hull(X)` -/

/-- Pop points from a reversed lower-right hull stack while `cross2D p q r ≤ 0`. -/
private noncomputable def pushHullStack : List (ℝ × ℝ) → ℝ × ℝ → List (ℝ × ℝ)
  | [], r => [r]
  | [p], r => [r, p]
  | q :: p :: rest, r =>
      if cross2D p q r ≤ 0 then pushHullStack (p :: rest) r
      else r :: q :: p :: rest

/-- Build the lower-right convex chain from a list of points with strictly increasing `x`
and `y`. -/
private noncomputable def buildLowerRightChain (pts : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  (pts.foldl pushHullStack []).reverse

/-- Lexicographic comparison on `ℝ × ℝ`. -/
private def lexLE (a b : ℝ × ℝ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)

private lemma lexLE_total : Std.Total lexLE :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total a.2 b.2 with hy | hy
      · exact Or.inl (Or.inr ⟨h, hy⟩)
      · exact Or.inr (Or.inr ⟨h.symm, hy⟩)
    · exact Or.inr (Or.inl h)⟩

private lemma lexLE_antisymm : Std.Antisymm lexLE :=
  ⟨fun a b h1 h2 ↦ by
    rcases h1 with h1 | ⟨hx1, hy1⟩ <;> rcases h2 with h2 | ⟨hx2, hy2⟩
    · linarith
    · linarith
    · linarith
    · exact Prod.ext hx1 (le_antisymm hy1 hy2)⟩

private lemma lexLE_trans : IsTrans (ℝ × ℝ) lexLE :=
  ⟨fun a b c h1 h2 ↦ by
    rcases h1 with h1 | ⟨hx1, hy1⟩ <;> rcases h2 with h2 | ⟨hx2, hy2⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (hx2 ▸ h1)
    · exact Or.inl (hx1.symm ▸ h2)
    · exact Or.inr ⟨hx1.trans hx2, le_trans hy1 hy2⟩⟩

/-- Pareto-undominated subset of `X`. -/
private noncomputable def paretoFinset (X : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  let _ : DecidablePred (fun q ↦ ¬ ∃ r ∈ X, Dominates r q) := Classical.decPred _
  X.filter fun q ↦ ¬ ∃ r ∈ X, Dominates r q

/-- Lexicographically sorted list of Pareto-undominated points of `X`. -/
private noncomputable def paretoSorted (X : Finset (ℝ × ℝ)) : List (ℝ × ℝ) :=
  let _ : DecidableRel lexLE := Classical.decRel _
  let _ : Std.Total lexLE := lexLE_total
  let _ : Std.Antisymm lexLE := lexLE_antisymm
  let _ : IsTrans (ℝ × ℝ) lexLE := lexLE_trans
  (paretoFinset X).sort lexLE

/-- Canonical sorted list of points in the lower-right convex hull `hull(X)` of a finite set
`X : Finset (ℝ × ℝ)`. -/
noncomputable def lowerRightHullList (X : Finset (ℝ × ℝ)) : List (ℝ × ℝ) :=
  buildLowerRightChain (paretoSorted X)

/-- The lower-right convex hull `hull(X)` as a `Finset (ℝ × ℝ)`. -/
noncomputable def lowerRightHull (X : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ) :=
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  (lowerRightHullList X).toFinset

/-- Membership in `lowerRightHull X` coincides with membership in `lowerRightHullList X`. -/
theorem mem_lowerRightHull_iff (X : Finset (ℝ × ℝ)) (p : ℝ × ℝ) :
    p ∈ lowerRightHull X ↔ p ∈ lowerRightHullList X := by
  unfold lowerRightHull
  let _ : DecidableEq (ℝ × ℝ) := Classical.decEq _
  exact List.mem_toFinset

/-- Tail of a `IsLowerRightChain` reversed stack preserves `IsLowerRightChain`. -/
private lemma chain_pop {q : ℝ × ℝ} {S : List (ℝ × ℝ)}
    (h : IsLowerRightChain (q :: S).reverse) : IsLowerRightChain S.reverse := by
  have hrev : (q :: S).reverse = S.reverse ++ [q] := by simp
  refine ⟨?_, ?_⟩
  · have hp := h.1
    rw [hrev, List.pairwise_append] at hp
    exact hp.1
  · intro i hi
    have hlen : (q :: S).reverse.length = S.reverse.length + 1 := by rw [hrev]; simp
    have hi' : i + 2 < (q :: S).reverse.length := by omega
    have hc := h.2 i hi'
    simpa only [hrev, List.getElem_append_left (by omega : i < S.reverse.length),
      List.getElem_append_left (by omega : i + 1 < S.reverse.length),
      List.getElem_append_left hi] using hc

/-- Key suffix characterization of `pushHullStack`: `pushHullStack S r = r :: tail` where `S`
splits as `popped ++ tail`, `r :: tail` has `IsLowerRightChain (r :: tail).reverse`, and if
`tail = pstar :: rest` then every popped point `x ∈ popped` satisfies
`OnOrAboveSegment pstar x r`. -/
private lemma pushHullStack_structure (S : List (ℝ × ℝ)) (r : ℝ × ℝ)
    (hchain : IsLowerRightChain S.reverse)
    (hgt : ∀ p ∈ S, p.1 < r.1 ∧ p.2 < r.2) :
    ∃ popped tail : List (ℝ × ℝ),
      S = popped ++ tail ∧
      pushHullStack S r = r :: tail ∧
      IsLowerRightChain (r :: tail).reverse ∧
      (popped ≠ [] → ∃ pstar rest, tail = pstar :: rest ∧
        ∀ x ∈ popped, OnOrAboveSegment pstar x r) := by
  induction hn : S.length using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    match S with
    | [] =>
      refine ⟨[], [], rfl, rfl,
        ⟨List.pairwise_singleton _ _, fun i hi ↦ by simp at hi⟩,
        fun h ↦ absurd rfl h⟩
    | [p] =>
      have hpr := hgt p (List.mem_cons_self ..)
      refine ⟨[], [p], rfl, rfl, ?_, fun h ↦ absurd rfl h⟩
      refine ⟨?_, fun i hi ↦ by simp at hi⟩
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      exact List.pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_singleton] at hy; exact hy ▸ hpr, List.pairwise_singleton _ _⟩
    | q :: p :: rest =>
      by_cases hcross : cross2D p q r ≤ 0
      · have hchain' : IsLowerRightChain (p :: rest).reverse := chain_pop hchain
        have hgt' : ∀ x ∈ p :: rest, x.1 < r.1 ∧ x.2 < r.2 :=
          fun x hx ↦ hgt x (List.mem_cons_of_mem _ hx)
        have hlt_len : (p :: rest).length < n := by simp at hn ⊢; omega
        obtain ⟨popped, tail, hS_eq, hpush, hres_chain, hpop_seg⟩ :=
          ih (p :: rest).length hlt_len (p :: rest) hchain' hgt' rfl
        have hpq : p.1 < q.1 := by
          have hp := hchain.1
          have hrev : (q :: p :: rest).reverse = rest.reverse ++ [p, q] := by simp
          rw [hrev, List.pairwise_append] at hp
          exact ((List.pairwise_cons.mp hp.2.1).1 q (List.mem_singleton_self _)).1
        have hqr : q.1 < r.1 := (hgt q (List.mem_cons_self ..)).1
        have hseg_pqr : OnOrAboveSegment p q r := by
          unfold cross2D at hcross
          exact ⟨hpq, hqr, by linarith⟩
        refine ⟨q :: popped, tail, by simp [hS_eq], by simp [pushHullStack, hcross, hpush],
          hres_chain, fun _ ↦ ?_⟩
        cases popped with
        | nil =>
          simp only [List.nil_append] at hS_eq
          refine ⟨p, rest, hS_eq.symm, fun x hx ↦ ?_⟩
          simp only [List.mem_singleton] at hx
          exact hx ▸ hseg_pqr
        | cons a as =>
          obtain ⟨pstar, rest', htail_eq, hseg_all⟩ := hpop_seg (by simp)
          refine ⟨pstar, rest', htail_eq, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · have hp_mem : p ∈ a :: as := by
              have : p = a := by injection hS_eq
              exact this ▸ List.mem_cons_self ..
            have hseg_pstar := hseg_all p hp_mem
            rcases hseg_pstar with ⟨h1, h2, h3⟩
            rcases hseg_pqr with ⟨h4, h5, h6⟩
            refine ⟨lt_trans h1 h4, h5, ?_⟩
            have hpr : 0 < r.1 - p.1 := by linarith
            have hmul : (r.1 - p.1) * ((r.2 - pstar.2) * (x.1 - pstar.1)) ≤
                (r.1 - p.1) * ((x.2 - pstar.2) * (r.1 - pstar.1)) := by nlinarith
            exact le_of_mul_le_mul_left hmul hpr
          · exact hseg_all x hx'
      · push Not at hcross
        refine ⟨[], q :: p :: rest, rfl, by simp [pushHullStack, not_le.mpr hcross], ?_,
          fun h ↦ absurd rfl h⟩
        have hrev : (r :: q :: p :: rest).reverse = (q :: p :: rest).reverse ++ [r] := by simp
        refine ⟨?_, ?_⟩
        · rw [hrev, List.pairwise_append]
          exact ⟨hchain.1, List.pairwise_singleton _ _, fun x hx y hy ↦ by
            simp only [List.mem_singleton] at hy; subst hy
            exact hgt x (List.mem_reverse.mp hx)⟩
        · intro i hi
          have hlen : (r :: q :: p :: rest).reverse.length =
              (q :: p :: rest).reverse.length + 1 := by simp
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ
              (by omega : i + 2 < (q :: p :: rest).reverse.length + 1)) with hlt | heq
          · have hc := hchain.2 i hlt
            simpa only [hrev,
              List.getElem_append_left (by omega : i < (q :: p :: rest).reverse.length),
              List.getElem_append_left (by omega : i + 1 < (q :: p :: rest).reverse.length),
              List.getElem_append_left hlt] using hc
          · have hrev2 : (r :: q :: p :: rest).reverse = rest.reverse ++ [p, q, r] := by simp
            have hi_eq : i = rest.reverse.length := by
              simp only [List.length_reverse, List.length_cons] at heq ⊢; omega
            have h0 : (r :: q :: p :: rest).reverse[i]'(by omega) = p := by simp [hrev2, hi_eq]
            have h1 : (r :: q :: p :: rest).reverse[i + 1]'(by omega) = q := by
              simp [hrev2, hi_eq]
            have h2 : (r :: q :: p :: rest).reverse[i + 2]'hi = r := by simp [hrev2, hi_eq]
            rw [h0, h1, h2]
            exact hcross

/-- Lifting `OnOrAboveSegment a z b` through `pushHullStack`: every point `z` covered by
two points of `S` is still either in `S' = pushHullStack S r` or covered by two points of `S'`. -/
private lemma lift_coverage_pushHullStack {S : List (ℝ × ℝ)} {r z : ℝ × ℝ}
    (hchain : IsLowerRightChain S.reverse)
    (hgt : ∀ p ∈ S, p.1 < r.1 ∧ p.2 < r.2)
    (huniq_x : ∀ p ∈ S, z.1 = p.1 → z = p)
    (hcov : z ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, OnOrAboveSegment a z b) :
    z ∈ pushHullStack S r ∨
      ∃ a ∈ pushHullStack S r, ∃ b ∈ pushHullStack S r, OnOrAboveSegment a z b := by
  obtain ⟨popped, tail, hS_eq, hpush, _, hpop_seg⟩ := pushHullStack_structure S r hchain hgt
  rw [hpush]
  have hmem_S : ∀ x ∈ S, x ∈ popped ∨ x ∈ tail := fun x hx ↦ by
    rw [hS_eq, List.mem_append] at hx; exact hx
  cases popped with
  | nil =>
    simp only [List.nil_append] at hS_eq
    subst hS_eq
    rcases hcov with hz | ⟨a, ha, b, hb, hseg⟩
    · exact Or.inl (List.mem_cons_of_mem _ hz)
    · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hseg⟩
  | cons u us =>
    obtain ⟨pstar, rest, htail_eq, hseg_pop⟩ := hpop_seg (by simp)
    have hpstar_mem : pstar ∈ r :: tail := List.mem_cons_of_mem _ (htail_eq ▸ List.mem_cons_self ..)
    have hr_mem : r ∈ r :: tail := List.mem_cons_self ..
    -- Helper: any `x ∈ tail` satisfies `x.1 ≤ pstar.1` and `x ∈ r :: tail`.
    have htail_le : ∀ x ∈ tail, x.1 ≤ pstar.1 := by
      intro x hx
      rw [htail_eq] at hx
      rcases List.mem_cons.mp hx with rfl | hxrest
      · exact le_rfl
      · have hp := hchain.1
        have hrev : S.reverse = rest.reverse ++ [pstar] ++ (u :: us).reverse := by
          simp [hS_eq, htail_eq, List.append_assoc]
        rw [hrev, List.pairwise_append, List.pairwise_append] at hp
        exact le_of_lt (hp.1.2.2 x (List.mem_reverse.mpr hxrest) pstar
          (List.mem_singleton_self _)).1
    rcases hcov with hz | ⟨a, ha, b, hb, hseg⟩
    · rcases hmem_S z hz with hzpop | hztail
      · exact Or.inr ⟨pstar, hpstar_mem, r, hr_mem, hseg_pop z hzpop⟩
      · exact Or.inl (List.mem_cons_of_mem _ hztail)
    · rcases hmem_S a ha with hapop | hatail <;> rcases hmem_S b hb with hbpop | hbtail
      · -- Both `a, b` popped: both on/above `(pstar, r)`.
        have hpa := hseg_pop a hapop
        have hpb := hseg_pop b hbpop
        refine Or.inr ⟨pstar, hpstar_mem, r, hr_mem, lt_trans hpa.1 hseg.1,
          lt_trans hseg.2.1 hpb.2.1, ?_⟩
        have hab : 0 < b.1 - a.1 := by linarith [hseg.1, hseg.2.1]
        have hmul : (b.1 - a.1) * ((r.2 - pstar.2) * (z.1 - pstar.1)) ≤
            (b.1 - a.1) * ((z.2 - pstar.2) * (r.1 - pstar.1)) := by
          nlinarith [hpa.1, hpa.2.1, hpa.2.2, hpb.1, hpb.2.1, hpb.2.2, hseg.1, hseg.2.1, hseg.2.2]
        exact le_of_mul_le_mul_left hmul hab
      · -- `a` popped (`pstar.1 < a.1`) and `b` in `tail` (`b.1 ≤ pstar.1`): impossible.
        have hpa := (hseg_pop a hapop).1
        have hbp := htail_le b hbtail
        linarith [hseg.1, hseg.2.1]
      · -- `a ∈ tail` (`a.1 ≤ pstar.1`) and `b` popped (`pstar.1 < b.1 < r.1`).
        have hpb := hseg_pop b hbpop
        have hap_le := htail_le a hatail
        rcases eq_or_lt_of_le hap_le with hap_eq | hap_lt
        · -- `a.1 = pstar.1` and both lie in `tail`: hence `a = pstar`.
          have ha_eq : a = pstar := by
            rw [htail_eq] at hatail
            rcases List.mem_cons.mp hatail with rfl | hrest
            · rfl
            · have hp := hchain.1
              have hrev : S.reverse = rest.reverse ++ [pstar] ++ (u :: us).reverse := by
                simp [hS_eq, htail_eq, List.append_assoc]
              rw [hrev, List.pairwise_append, List.pairwise_append] at hp
              have hlt := (hp.1.2.2 a (List.mem_reverse.mpr hrest) pstar
                (List.mem_singleton_self _)).1
              linarith
          subst ha_eq
          refine Or.inr ⟨a, List.mem_cons_of_mem _ hatail, r, hr_mem, hseg.1,
            lt_trans hseg.2.1 hpb.2.1, ?_⟩
          have hba : 0 < b.1 - a.1 := by linarith [hseg.1, hseg.2.1]
          have hmul : (b.1 - a.1) * ((r.2 - a.2) * (z.1 - a.1)) ≤
              (b.1 - a.1) * ((z.2 - a.2) * (r.1 - a.1)) := by
            nlinarith [hpb.1, hpb.2.1, hpb.2.2, hseg.1, hseg.2.1, hseg.2.2]
          exact le_of_mul_le_mul_left hmul hba
        · -- `a.1 < pstar.1 < b.1`: since `a, pstar, b` are in `S.reverse`, `cross2D a pstar b > 0`.
          have hrev : S.reverse = rest.reverse ++ [pstar] ++ (u :: us).reverse := by
            simp [hS_eq, htail_eq, List.append_assoc]
          have ha_rest : a ∈ rest.reverse := by
            rw [htail_eq] at hatail
            rcases List.mem_cons.mp hatail with rfl | hrest
            · exact absurd rfl (ne_of_lt hap_lt)
            · exact List.mem_reverse.mpr hrest
          have hb_pop : b ∈ (u :: us).reverse := List.mem_reverse.mpr hbpop
          obtain ⟨ia, hia, ha_get⟩ := List.getElem_of_mem ha_rest
          obtain ⟨ib, hib, hb_get⟩ := List.getElem_of_mem hb_pop
          have hlen_rp : (rest.reverse ++ [pstar]).length = rest.reverse.length + 1 := by simp
          have hlen_S : S.reverse.length = rest.reverse.length + 1 + (u :: us).reverse.length := by
            rw [hrev]; simp; omega
          have hc_apb := hchain.cross2D_pos (i := ia) (j := rest.reverse.length)
            (k := rest.reverse.length + 1 + ib) hia (by omega) (by omega)
          have hget_a : S.reverse[ia]'(by omega) = a := by
            simp only [hrev, List.append_assoc, List.getElem_append_left hia, ha_get]
          have hget_p : S.reverse[rest.reverse.length]'(by omega) = pstar := by
            simp [hrev]
          have hget_b : S.reverse[rest.reverse.length + 1 + ib]'(by omega) = b := by
            have hle_rp : (rest.reverse ++ [pstar]).length ≤ rest.reverse.length + 1 + ib := by
              omega
            have hsub_eq :
                rest.reverse.length + 1 + ib - (rest.reverse ++ [pstar]).length = ib := by
              omega
            simp only [hrev, List.getElem_append_right hle_rp, hsub_eq, hb_get]
          rw [hget_a, hget_p, hget_b] at hc_apb
          unfold cross2D at hc_apb
          rcases lt_trichotomy z.1 pstar.1 with hzp | hzp | hzp
          · -- `a.1 < z.1 < pstar.1`: `z` is on/above `(a, pstar)`.
            refine Or.inr ⟨a, List.mem_cons_of_mem _ hatail, pstar, hpstar_mem, hseg.1, hzp, ?_⟩
            have hba : 0 < b.1 - a.1 := by linarith [hseg.1, hseg.2.1]
            have hmul : (b.1 - a.1) * ((pstar.2 - a.2) * (z.1 - a.1)) ≤
                (b.1 - a.1) * ((z.2 - a.2) * (pstar.1 - a.1)) := by
              nlinarith [hseg.1, hseg.2.1, hseg.2.2, hc_apb]
            exact le_of_mul_le_mul_left hmul hba
          · -- `z.1 = pstar.1`: by `huniq_x`, `z = pstar ∈ r :: tail`.
            have hpstar_S : pstar ∈ S := by rw [hS_eq, htail_eq]; simp
            exact Or.inl (huniq_x pstar hpstar_S hzp ▸ hpstar_mem)
          · -- `pstar.1 < z.1 < b.1 < r.1`: `z` is on/above `(pstar, b)` and `(pstar, r)`.
            refine Or.inr ⟨pstar, hpstar_mem, r, hr_mem, hzp, lt_trans hseg.2.1 hpb.2.1, ?_⟩
            have hba : 0 < b.1 - a.1 := by linarith [hseg.1, hseg.2.1]
            have hbp : 0 < b.1 - pstar.1 := by linarith [hpb.1]
            -- First show `z` is on/above `(pstar, b)`:
            have hz_pb : (b.2 - pstar.2) * (z.1 - pstar.1) ≤ (z.2 - pstar.2) * (b.1 - pstar.1) := by
              have hmul : (b.1 - a.1) * ((b.2 - pstar.2) * (z.1 - pstar.1)) ≤
                  (b.1 - a.1) * ((z.2 - pstar.2) * (b.1 - pstar.1)) := by
                nlinarith [hseg.1, hseg.2.1, hseg.2.2, hc_apb]
              exact le_of_mul_le_mul_left hmul hba
            have hmul2 : (b.1 - pstar.1) * ((r.2 - pstar.2) * (z.1 - pstar.1)) ≤
                (b.1 - pstar.1) * ((z.2 - pstar.2) * (r.1 - pstar.1)) := by
              nlinarith [hpb.1, hpb.2.1, hpb.2.2, hz_pb]
            exact le_of_mul_le_mul_left hmul2 hbp
      · -- Both `a, b ∈ tail`.
        exact Or.inr ⟨a, List.mem_cons_of_mem _ hatail, b, List.mem_cons_of_mem _ hbtail, hseg⟩

/-- Folding `pushHullStack` across a strictly increasing `(x, y)` list yields a lower-right chain
covering every element of the list. -/
private lemma foldl_pushHullStack_spec (pts : List (ℝ × ℝ))
    (hpts : pts.Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2)) :
    (∀ p ∈ (pts.foldl pushHullStack []).reverse, p ∈ pts) ∧
    IsLowerRightChain (pts.foldl pushHullStack []).reverse ∧
    (∀ z ∈ pts, z ∈ (pts.foldl pushHullStack []).reverse ∨
      ∃ a ∈ (pts.foldl pushHullStack []).reverse,
      ∃ b ∈ (pts.foldl pushHullStack []).reverse, OnOrAboveSegment a z b) := by
  have hgen : ∀ (pref suff : List (ℝ × ℝ)),
      (pref ++ suff).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) →
      ((∀ p ∈ pref.foldl pushHullStack [], p ∈ pref) ∧
        IsLowerRightChain (pref.foldl pushHullStack []).reverse ∧
        (∀ z ∈ pref, z ∈ pref.foldl pushHullStack [] ∨
          ∃ a ∈ pref.foldl pushHullStack [], ∃ b ∈ pref.foldl pushHullStack [],
            OnOrAboveSegment a z b)) →
      (∀ p ∈ (pref ++ suff).foldl pushHullStack [], p ∈ pref ++ suff) ∧
      IsLowerRightChain ((pref ++ suff).foldl pushHullStack []).reverse ∧
      (∀ z ∈ pref ++ suff, z ∈ (pref ++ suff).foldl pushHullStack [] ∨
        ∃ a ∈ (pref ++ suff).foldl pushHullStack [],
        ∃ b ∈ (pref ++ suff).foldl pushHullStack [], OnOrAboveSegment a z b) := by
    intro pref suff
    induction suff generalizing pref with
    | nil =>
      intro _ hinv
      simpa using hinv
    | cons r rs ih =>
      intro hpair ⟨hsub, hchain, hcov⟩
      have hpair' : ((pref ++ [r]) ++ rs).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) := by
        simpa [List.append_assoc] using hpair
      have hpref_r : ∀ p ∈ pref, p.1 < r.1 ∧ p.2 < r.2 := by
        have hp := (List.pairwise_append.mp hpair).2.2
        exact fun p hp' ↦ hp p hp' r (List.mem_cons_self ..)
      set S := pref.foldl pushHullStack []
      have hgt : ∀ p ∈ S, p.1 < r.1 ∧ p.2 < r.2 := fun p hp ↦ hpref_r p (hsub p hp)
      obtain ⟨popped, tail, hS_eq, hpush, hchain_next, _⟩ :=
        pushHullStack_structure S r hchain hgt
      have hstep_fold : (pref ++ [r]).foldl pushHullStack [] = pushHullStack S r := by
        simp [S]
      have hsub_next : ∀ p ∈ pushHullStack S r, p ∈ pref ++ [r] := by
        intro p hp
        rw [hpush] at hp
        rcases List.mem_cons.mp hp with rfl | hptail
        · simp
        · exact List.mem_append_left _
            (hsub p (by rw [hS_eq]; exact List.mem_append_right _ hptail))
      have hcov_next : ∀ z ∈ pref ++ [r],
          z ∈ pushHullStack S r ∨
            ∃ a ∈ pushHullStack S r, ∃ b ∈ pushHullStack S r, OnOrAboveSegment a z b := by
        intro z hz
        rcases List.mem_append.mp hz with hzpref | hzr
        · have huniq_x : ∀ p ∈ S, z.1 = p.1 → z = p := by
            intro p hp hzx
            have hp_pref := hsub p hp
            have hpp := (List.pairwise_append.mp hpair).1
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzpref
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp_pref
            rcases lt_trichotomy i j with hij | rfl | hji
            · linarith [(List.pairwise_iff_getElem.mp hpp i j hi hj hij).1]
            · rfl
            · linarith [(List.pairwise_iff_getElem.mp hpp j i hj hi hji).1]
          exact lift_coverage_pushHullStack hchain hgt huniq_x (hcov z hzpref)
        · simp only [List.mem_singleton] at hzr
          subst hzr
          exact Or.inl (by rw [hpush]; exact List.mem_cons_self ..)
      have hih := ih (pref ++ [r]) hpair'
        (by rw [hstep_fold]; exact ⟨hsub_next, hpush ▸ hchain_next, hcov_next⟩)
      simpa [List.append_assoc] using hih
  have hbase : (∀ p ∈ ([] : List (ℝ × ℝ)).foldl pushHullStack [], p ∈ ([] : List (ℝ × ℝ))) ∧
      IsLowerRightChain (([] : List (ℝ × ℝ)).foldl pushHullStack []).reverse ∧
      (∀ z ∈ ([] : List (ℝ × ℝ)), z ∈ ([] : List (ℝ × ℝ)).foldl pushHullStack [] ∨
        ∃ a ∈ ([] : List (ℝ × ℝ)).foldl pushHullStack [],
        ∃ b ∈ ([] : List (ℝ × ℝ)).foldl pushHullStack [], OnOrAboveSegment a z b) := by
    refine ⟨fun _ h ↦ ?_, ⟨List.Pairwise.nil, fun _ hi ↦ by simp at hi⟩, fun _ h ↦ ?_⟩ <;>
      cases h
  have hres := hgen [] pts (by simpa using hpts) hbase
  simp only [List.nil_append] at hres
  refine ⟨fun p hp ↦ hres.1 p (List.mem_reverse.mp hp), hres.2.1, fun z hz ↦ ?_⟩
  rcases hres.2.2 z hz with hmem | ⟨a, ha, b, hb, hseg⟩
  · exact Or.inl (List.mem_reverse.mpr hmem)
  · exact Or.inr ⟨a, List.mem_reverse.mpr ha, b, List.mem_reverse.mpr hb, hseg⟩

/-- Every point of a finite set `X` is either Pareto-undominated or dominated by some
Pareto-undominated point in `X`. -/
private lemma exists_pareto_dominating {X : Finset (ℝ × ℝ)} {q : ℝ × ℝ} (hq : q ∈ X)
    (hdom : ∃ r ∈ X, Dominates r q) :
    ∃ r ∈ X, (¬ ∃ s ∈ X, Dominates s r) ∧ Dominates r q := by
  classical
  let doms := X.filter fun r ↦ Dominates r q
  have hne : doms.Nonempty := by
    obtain ⟨r, hr, hdr⟩ := hdom
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hdr⟩⟩
  obtain ⟨r, hr_mem, hrmax⟩ := Finset.exists_max_image doms (fun p ↦ p.1 - p.2) hne
  obtain ⟨hrX, hdrq⟩ := Finset.mem_filter.mp hr_mem
  refine ⟨r, hrX, ?_, hdrq⟩
  rintro ⟨s, hsX, hdsr⟩
  have hdsq : Dominates s q := by
    rcases hdsr with ⟨hsr, hrx, hry⟩
    rcases hdrq with ⟨hrq, hqx, hqy⟩
    have hsq : s ≠ q := by
      intro heq; subst heq
      exact hsr (Prod.ext (le_antisymm hqx hrx) (le_antisymm hry hqy))
    exact ⟨hsq, le_trans hqx hrx, le_trans hry hqy⟩
  have hs_mem : s ∈ doms := Finset.mem_filter.mpr ⟨hsX, hdsq⟩
  have hle := hrmax s hs_mem
  rcases hdsr with ⟨hsr, hrx, hry⟩
  rcases eq_or_lt_of_le hrx with hxeq | hxlt
  · rcases eq_or_lt_of_le hry with hyeq | hylt
    · exact hsr (Prod.ext hxeq.symm hyeq)
    · linarith
  · linarith

/-- Membership in `paretoFinset X`. -/
private lemma mem_paretoFinset {X : Finset (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ paretoFinset X ↔ q ∈ X ∧ ¬ ∃ r ∈ X, Dominates r q := by
  unfold paretoFinset
  let _ : DecidablePred (fun q ↦ ¬ ∃ r ∈ X, Dominates r q) := Classical.decPred _
  exact Finset.mem_filter

/-- Membership in `paretoSorted X`. -/
private lemma mem_paretoSorted {X : Finset (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ paretoSorted X ↔ q ∈ paretoFinset X := by
  unfold paretoSorted
  let _ : DecidableRel lexLE := Classical.decRel _
  let _ : Std.Total lexLE := lexLE_total
  let _ : Std.Antisymm lexLE := lexLE_antisymm
  let _ : IsTrans (ℝ × ℝ) lexLE := lexLE_trans
  exact Finset.mem_sort lexLE

/-- `paretoSorted X` has strictly increasing `x` and `y` coordinates. -/
private lemma pairwise_paretoSorted (X : Finset (ℝ × ℝ)) :
    (paretoSorted X).Pairwise (fun a b ↦ a.1 < b.1 ∧ a.2 < b.2) := by
  have hpw : (paretoSorted X).Pairwise lexLE := by
    unfold paretoSorted
    let _ : DecidableRel lexLE := Classical.decRel _
    let _ : Std.Total lexLE := lexLE_total
    let _ : Std.Antisymm lexLE := lexLE_antisymm
    let _ : IsTrans (ℝ × ℝ) lexLE := lexLE_trans
    exact (paretoFinset X).pairwise_sort lexLE
  have hnd : (paretoSorted X).Nodup := by
    unfold paretoSorted
    let _ : DecidableRel lexLE := Classical.decRel _
    let _ : Std.Total lexLE := lexLE_total
    let _ : Std.Antisymm lexLE := lexLE_antisymm
    let _ : IsTrans (ℝ × ℝ) lexLE := lexLE_trans
    exact (paretoFinset X).sort_nodup lexLE
  rw [List.pairwise_iff_getElem] at hpw ⊢
  intro i j hi hj hij
  have hle := hpw i j hi hj hij
  have hne : (paretoSorted X)[i] ≠ (paretoSorted X)[j] := fun heq ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    have : i = j := congrArg Fin.val hinj
    omega
  have hi_mem := mem_paretoFinset.mp (mem_paretoSorted.mp (List.getElem_mem hi))
  have hj_mem := mem_paretoFinset.mp (mem_paretoSorted.mp (List.getElem_mem hj))
  rcases hle with hxlt | ⟨hxeq, hyle⟩
  · refine ⟨hxlt, ?_⟩
    by_contra hge
    push Not at hge
    exact hi_mem.2 ⟨(paretoSorted X)[j], hj_mem.1, hne.symm, le_of_lt hxlt, hge⟩
  · exfalso
    exact hj_mem.2 ⟨(paretoSorted X)[i], hi_mem.1, hne, le_of_eq hxeq.symm, hyle⟩

/-- `lowerRightHullList X` is a strictly-convex lower-right chain. -/
theorem isLowerRightChain_lowerRightHullList (X : Finset (ℝ × ℝ)) :
    IsLowerRightChain (lowerRightHullList X) :=
  (foldl_pushHullStack_spec (paretoSorted X) (pairwise_paretoSorted X)).2.1

/-- **Existence of the lower-right convex hull**: `lowerRightHull X` satisfies Definition 1
(`IsLowerRightConvexHull X (lowerRightHull X)`). -/
theorem isLowerRightConvexHull_lowerRightHull (X : Finset (ℝ × ℝ)) :
    IsLowerRightConvexHull X (lowerRightHull X) := by
  have hspec := foldl_pushHullStack_spec (paretoSorted X) (pairwise_paretoSorted X)
  set H := lowerRightHullList X
  have hH_def : H = ((paretoSorted X).foldl pushHullStack []).reverse := rfl
  have hsub_ps : ∀ p ∈ H, p ∈ paretoSorted X := hspec.1
  have hchain : IsLowerRightChain H := hspec.2.1
  have hcov_ps : ∀ z ∈ paretoSorted X, z ∈ H ∨ ∃ a ∈ H, ∃ b ∈ H, OnOrAboveSegment a z b :=
    hspec.2.2
  have hH_mem : ∀ p, p ∈ lowerRightHull X ↔ p ∈ H := fun p ↦ mem_lowerRightHull_iff X p
  refine ⟨fun p hp ↦ (mem_paretoFinset.mp (mem_paretoSorted.mp (hsub_ps p ((hH_mem p).mp hp)))).1,
    fun q hqX ↦ ?_⟩
  constructor
  · intro hq_notH
    by_cases hqp : q ∈ paretoFinset X
    · rcases hcov_ps q (mem_paretoSorted.mpr hqp) with hmem | ⟨a, ha, b, hb, hseg⟩
      · exact absurd ((hH_mem q).mpr hmem) hq_notH
      · exact Or.inr ⟨a, (hH_mem a).mpr ha, b, (hH_mem b).mpr hb, hseg⟩
    · have hdom : ∃ r ∈ X, Dominates r q := by
        by_contra hno
        exact hqp (mem_paretoFinset.mpr ⟨hqX, hno⟩)
      obtain ⟨r, hrX, hr_ndom, hdrq⟩ := exists_pareto_dominating hqX hdom
      have hrp : r ∈ paretoFinset X := mem_paretoFinset.mpr ⟨hrX, hr_ndom⟩
      rcases hcov_ps r (mem_paretoSorted.mpr hrp) with hrH | ⟨a, ha, b, hb, hseg⟩
      · exact Or.inl ⟨r, (hH_mem r).mpr hrH, hdrq⟩
      · have hab_y : a.2 < b.2 := by
          obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem ha
          obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hb
          rcases lt_trichotomy ia ib with hij | rfl | hji
          · exact (List.pairwise_iff_getElem.mp hchain.1 ia ib hia hib hij).2
          · linarith [hseg.1, hseg.2.1]
          · linarith [(List.pairwise_iff_getElem.mp hchain.1 ib ia hib hia hji).1,
              hseg.1, hseg.2.1]
        rcases le_or_gt q.1 a.1 with hqa | haq
        · have har_y : a.2 < r.2 := by
            have h1 : 0 < (b.2 - a.2) * (r.1 - a.1) :=
              mul_pos (by linarith) (by linarith [hseg.1])
            nlinarith [hseg.1, hseg.2.1, hseg.2.2]
          have haq_ne : a ≠ q := fun heq ↦ by rw [heq] at har_y; linarith [hdrq.2.2]
          exact Or.inl ⟨a, (hH_mem a).mpr ha, haq_ne, hqa, le_of_lt (lt_of_lt_of_le har_y hdrq.2.2)⟩
        · refine Or.inr ⟨a, (hH_mem a).mpr ha, b, (hH_mem b).mpr hb, haq,
            lt_of_le_of_lt hdrq.2.1 hseg.2.1, ?_⟩
          nlinarith [hseg.1, hseg.2.1, hseg.2.2, hdrq.2.1, hdrq.2.2, hab_y]
  · intro hor hqH
    have hqL := (hH_mem q).mp hqH
    rcases hor with ⟨r, hrH, hdom⟩ | ⟨a, haH, b, hbH, hseg⟩
    · have hrL := (hH_mem r).mp hrH
      obtain ⟨iq, hiq, rfl⟩ := List.getElem_of_mem hqL
      obtain ⟨ir, hir, rfl⟩ := List.getElem_of_mem hrL
      rcases lt_trichotomy iq ir with hij | rfl | hji
      · have hlt := List.pairwise_iff_getElem.mp hchain.1 iq ir hiq hir hij
        linarith [hdom.2.2]
      · exact hdom.1 rfl
      · have hlt := List.pairwise_iff_getElem.mp hchain.1 ir iq hir hiq hji
        linarith [hdom.2.1]
    · have haL := (hH_mem a).mp haH
      have hbL := (hH_mem b).mp hbH
      obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem haL
      obtain ⟨iq, hiq, rfl⟩ := List.getElem_of_mem hqL
      obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hbL
      have hiaq : ia < iq := by
        rcases lt_trichotomy ia iq with h | rfl | h
        · exact h
        · linarith [hseg.1]
        · linarith [(List.pairwise_iff_getElem.mp hchain.1 iq ia hiq hia h).1, hseg.1]
      have hiqb : iq < ib := by
        rcases lt_trichotomy iq ib with h | rfl | h
        · exact h
        · linarith [hseg.2.1]
        · linarith [(List.pairwise_iff_getElem.mp hchain.1 ib iq hib hiq h).1, hseg.2.1]
      have hc := hchain.cross2D_pos hiaq hiqb hib
      unfold cross2D at hc
      linarith [hseg.2.2]

/-! ### Theorem 4 (`thr:optimal_on_convex_hull`, `main.tex:475`) -/

/-- A nonempty finite point set `X` has a nonempty lower-right convex hull `H`. -/
theorem IsLowerRightConvexHull.nonempty {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) (hX : X.Nonempty) : H.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨q, hq⟩ := hX
  have hnot : q ∉ H := by simp [hemp]
  rcases (hH.2 q hq).mp hnot with ⟨r, hr, _⟩ | ⟨p, hp, _⟩
  · simp [hemp] at hr
  · simp [hemp] at hp

/-- Generalized **Theorem 4 (`thr:optimal_on_convex_hull`, `main.tex:475`)**:
for any nonempty finite point set `X` with lower-right convex hull `H` and any `m, n : ℝ`
satisfying `m + p.1 ≥ 0` and `n + p.2 > 0` on `X`, the maximum of `(m + p.1) / (n + p.2)` over
`X` equals its maximum over `H`. -/
theorem optimal_on_convex_hull_general {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) (hX : X.Nonempty)
    {m n : ℝ} (hpos : ∀ p ∈ X, 0 ≤ m + p.1 ∧ 0 < n + p.2) :
    X.sup' hX (fun p ↦ (m + p.1) / (n + p.2)) =
      H.sup' (hH.nonempty hX) (fun p ↦ (m + p.1) / (n + p.2)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun q hqX ↦ ?_
    by_cases hqH : q ∈ H
    · exact Finset.le_sup' (fun p ↦ (m + p.1) / (n + p.2)) hqH
    · rcases (hH.2 q hqX).mp hqH with ⟨r, hrH, hdom⟩ | ⟨p, hpH, r, hrH, hseg⟩
      · have hle : (m + q.1) / (n + q.2) ≤ (m + r.1) / (n + r.2) := by
          have hq := hpos q hqX
          have hr := hpos r (hH.1 hrH)
          rw [div_le_div_iff₀ hq.2 hr.2]
          nlinarith [hdom.2.1, hdom.2.2, hq.1, hr.1, hq.2, hr.2]
        exact le_trans hle (Finset.le_sup' (fun p ↦ (m + p.1) / (n + p.2)) hrH)
      · -- `q` lies on or above segment `(p, r)` with `p, r ∈ H`:
        -- mediant inequality bounds `(m + q.1) / (n + q.2)` by the better of `p` and `r`.
        have hp_pos := hpos p (hH.1 hpH)
        have hq_pos := hpos q hqX
        have hr_pos := hpos r (hH.1 hrH)
        rcases le_total ((m + p.1) / (n + p.2)) ((m + r.1) / (n + r.2)) with hpr | hrp
        · have hle : (m + q.1) / (n + q.2) ≤ (m + r.1) / (n + r.2) := by
            rw [div_le_div_iff₀ hp_pos.2 hr_pos.2] at hpr
            rw [div_le_div_iff₀ hq_pos.2 hr_pos.2]
            have h1 : 0 < r.1 - p.1 := by linarith [hseg.1, hseg.2.1]
            have hmul : (r.1 - p.1) * ((m + q.1) * (n + r.2)) ≤
                (r.1 - p.1) * ((m + r.1) * (n + q.2)) := by
              nlinarith [hseg.1, hseg.2.1, hseg.2.2, hpr, hp_pos.1, hr_pos.1, hq_pos.2, hr_pos.2]
            exact le_of_mul_le_mul_left hmul h1
          exact le_trans hle (Finset.le_sup' (fun x ↦ (m + x.1) / (n + x.2)) hrH)
        · have hle : (m + q.1) / (n + q.2) ≤ (m + p.1) / (n + p.2) := by
            rw [div_le_div_iff₀ hr_pos.2 hp_pos.2] at hrp
            rw [div_le_div_iff₀ hq_pos.2 hp_pos.2]
            have h1 : 0 < r.1 - p.1 := by linarith [hseg.1, hseg.2.1]
            have hmul : (r.1 - p.1) * ((m + q.1) * (n + p.2)) ≤
                (r.1 - p.1) * ((m + p.1) * (n + q.2)) := by
              nlinarith [hseg.1, hseg.2.1, hseg.2.2, hrp, hp_pos.1, hr_pos.1, hq_pos.2, hp_pos.2]
            exact le_of_mul_le_mul_left hmul h1
          exact le_trans hle (Finset.le_sup' (fun x ↦ (m + x.1) / (n + x.2)) hpH)
  · refine Finset.sup'_le _ _ fun p hpH ↦
      Finset.le_sup' (fun x ↦ (m + x.1) / (n + x.2)) (hH.1 hpH)

/-- **Theorem 4 (`thr:optimal_on_convex_hull`, `main.tex:475`)**:
let `X` be a nonempty finite set of positive points `(m_i, n_i)` (`m_i > 0`, `n_i > 0`), and
let `H = hull(X)` be its lower-right convex hull. For any `m, n ≥ 0`,
`max_{p ∈ X} (m + p.1) / (n + p.2) = max_{p ∈ H} (m + p.1) / (n + p.2)`. -/
theorem optimal_on_convex_hull {X H : Finset (ℝ × ℝ)}
    (hH : IsLowerRightConvexHull X H) (hX : X.Nonempty)
    (hpos : ∀ p ∈ X, 0 < p.1 ∧ 0 < p.2) {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) :
    X.sup' hX (fun p ↦ (m + p.1) / (n + p.2)) =
      H.sup' (hH.nonempty hX) (fun p ↦ (m + p.1) / (n + p.2)) :=
  optimal_on_convex_hull_general hH hX fun p hp ↦
    ⟨by linarith [(hpos p hp).1], by linarith [(hpos p hp).2]⟩

/-! ### Definition 2, Lemma 1 (`bound_decreasing`), and Lemma 2 (`main.tex:518-558`) -/

/-- **Definition 2 (`main.tex:518`)**: inverse slope `s(p, q) = (m_q - m_p) / (n_q - n_p)`. -/
@[expose] noncomputable def invSlope (p q : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) / (q.2 - p.2)

/-- Quotient formula for the inverse slope `invSlope`. -/
theorem invSlope_eq_div (p q : ℝ × ℝ) : invSlope p q = (q.1 - p.1) / (q.2 - p.2) := rfl

/-- **Definition 2 (`main.tex:518`)**: bias term `b(p, q) = (m_q n_p - m_p n_q) / (n_q - n_p)`. -/
@[expose] noncomputable def hullBias (p q : ℝ × ℝ) : ℝ :=
  (q.1 * p.2 - p.1 * q.2) / (q.2 - p.2)

/-- Quotient formula for the bias term `hullBias`. -/
theorem hullBias_eq_div (p q : ℝ × ℝ) :
    hullBias p q = (q.1 * p.2 - p.1 * q.2) / (q.2 - p.2) := rfl

/-- Algebraic identity `b(p, q) = n_p * s(p, q) - m_p` whenever `n_p ≠ n_q`. -/
theorem hullBias_eq_left {p q : ℝ × ℝ} (hne : q.2 - p.2 ≠ 0) :
    hullBias p q = p.2 * invSlope p q - p.1 := by
  unfold hullBias invSlope
  field_simp [hne]
  ring

/-- Algebraic identity `b(p, q) = n_q * s(p, q) - m_q` whenever `n_p ≠ n_q`. -/
theorem hullBias_eq_right {p q : ℝ × ℝ} (hne : q.2 - p.2 ≠ 0) :
    hullBias p q = q.2 * invSlope p q - q.1 := by
  unfold hullBias invSlope
  field_simp [hne]
  ring

/-- Inverse slope is monotonically decreasing along any convex lower-right triple `p, q, r`. -/
theorem invSlope_anti {p q r : ℝ × ℝ}
    (hpqy : p.2 < q.2) (hqry : q.2 < r.2) (hcross : 0 ≤ cross2D p q r) :
    invSlope q r ≤ invSlope p q := by
  unfold invSlope cross2D at *
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Bias term `b(p, q)` is monotonically decreasing along any convex lower-right triple with
`0 ≤ q.2`. -/
theorem hullBias_anti {p q r : ℝ × ℝ}
    (hpqy : p.2 < q.2) (hqry : q.2 < r.2) (hq2 : 0 ≤ q.2) (hcross : 0 ≤ cross2D p q r) :
    hullBias q r ≤ hullBias p q := by
  rw [hullBias_eq_left (by linarith), hullBias_eq_right (by linarith)]
  have hs := invSlope_anti hpqy hqry hcross
  nlinarith

/-- **Lemma 1 (`bound_decreasing`, `main.tex:524`)** in triple form:
for three consecutive points `p, q, r` on a lower-right convex hull (with `0 ≤ q.2`) and any
`n ≥ 0`, `n * s(q, r) + b(q, r) ≤ n * s(p, q) + b(p, q)`. -/
theorem bound_decreasing {p q r : ℝ × ℝ}
    (hpqy : p.2 < q.2) (hqry : q.2 < r.2) (hq2 : 0 ≤ q.2) (hcross : 0 ≤ cross2D p q r)
    {n : ℝ} (hn : 0 ≤ n) :
    n * invSlope q r + hullBias q r ≤ n * invSlope p q + hullBias p q := by
  have hs := invSlope_anti hpqy hqry hcross
  have hb := hullBias_anti hpqy hqry hq2 hcross
  nlinarith

/-- **Lemma 1 (`bound_decreasing`, `main.tex:524`)** directly on three consecutive points
`H[i], H[i+1], H[i+2]` of `lowerRightHullList X`. -/
theorem bound_decreasing_of_consecutive {X : Finset (ℝ × ℝ)}
    (hnonneg : ∀ p ∈ X, 0 ≤ p.2)
    {i : ℕ} (hi : i + 2 < (lowerRightHullList X).length) {n : ℝ} (hn : 0 ≤ n) :
    let H := lowerRightHullList X
    n * invSlope H[i + 1] H[i + 2] + hullBias H[i + 1] H[i + 2] ≤
      n * invSlope H[i] H[i + 1] + hullBias H[i] H[i + 1] := by
  dsimp only
  set H := lowerRightHullList X
  have hi' : i + 2 < H.length := hi
  have hchain : IsLowerRightChain H := isLowerRightChain_lowerRightHullList X
  have hpq := (List.pairwise_iff_getElem.mp hchain.1 i (i + 1) (by omega) (by omega) (by omega)).2
  have hqr := (List.pairwise_iff_getElem.mp hchain.1 (i + 1) (i + 2) (by omega) hi' (by omega)).2
  have hc := le_of_lt (hchain.2 i hi')
  have hqX : H[i + 1] ∈ X :=
    (isLowerRightConvexHull_lowerRightHull X).1
      ((mem_lowerRightHull_iff X H[i + 1]).mpr (List.getElem_mem (by omega)))
  exact bound_decreasing hpq hqr (hnonneg _ hqX) hc hn

/-- Exact threshold characterization comparing consecutive hull points `p, q`:
`(m + p.1) / (n + p.2) ≤ (m + q.1) / (n + q.2) ↔ m ≤ n * s(p, q) + b(p, q)`. -/
theorem hull_density_le_iff_le_bound {p q : ℝ × ℝ} {m n : ℝ}
    (hpqy : p.2 < q.2) (hnp : 0 < n + p.2) (hnq : 0 < n + q.2) :
    (m + p.1) / (n + p.2) ≤ (m + q.1) / (n + q.2) ↔
      m ≤ n * invSlope p q + hullBias p q := by
  have hdiff : 0 < q.2 - p.2 := by linarith
  rw [div_le_div_iff₀ hnp hnq]
  unfold invSlope hullBias
  have hrhs : n * ((q.1 - p.1) / (q.2 - p.2)) + (q.1 * p.2 - p.1 * q.2) / (q.2 - p.2) =
      (n * (q.1 - p.1) + (q.1 * p.2 - p.1 * q.2)) / (q.2 - p.2) := by
    field_simp [ne_of_gt hdiff]
  rw [hrhs, le_div_iff₀ hdiff]
  constructor <;> intro h <;> nlinarith

/-- **Lemma 2 (`main.tex:548`)**:
let `p, q, r` be three consecutive points in `hull(X)` (`lowerRightHullList X`) with `0 < n + y`
(in particular for positive points and `m, n ≥ 0`). If `q` optimizes `(m_i + m) / (n_i + n)`
over `hull(X)`, then
`n * s(q, r) + b(q, r) ≤ m ≤ n * s(p, q) + b(p, q)`. -/
theorem optimal_hull_point_bounds {X : Finset (ℝ × ℝ)}
    (hpos : ∀ p ∈ X, 0 < p.2)
    {i : ℕ} (hi : i + 2 < (lowerRightHullList X).length)
    {m n : ℝ} (hn : 0 ≤ n)
    (hopt : ∀ z ∈ lowerRightHull X,
      (z.1 + m) / (z.2 + n) ≤
        ((lowerRightHullList X)[i + 1].1 + m) / ((lowerRightHullList X)[i + 1].2 + n)) :
    let H := lowerRightHullList X
    n * invSlope H[i + 1] H[i + 2] + hullBias H[i + 1] H[i + 2] ≤ m ∧
      m ≤ n * invSlope H[i] H[i + 1] + hullBias H[i] H[i + 1] := by
  dsimp only
  set H := lowerRightHullList X
  have hi' : i + 2 < H.length := hi
  have hchain : IsLowerRightChain H := isLowerRightChain_lowerRightHullList X
  have hpq := (List.pairwise_iff_getElem.mp hchain.1 i (i + 1) (by omega) (by omega) (by omega)).2
  have hqr := (List.pairwise_iff_getElem.mp hchain.1 (i + 1) (i + 2) (by omega) hi' (by omega)).2
  have hH := isLowerRightConvexHull_lowerRightHull X
  have hmemH : ∀ k (hk : k < H.length), H[k] ∈ lowerRightHull X := fun k hk ↦
    (mem_lowerRightHull_iff X H[k]).mpr (List.getElem_mem hk)
  have hnp : 0 < n + H[i].2 := by linarith [hpos _ (hH.1 (hmemH i (by omega)))]
  have hnq : 0 < n + H[i + 1].2 := by linarith [hpos _ (hH.1 (hmemH (i + 1) (by omega)))]
  have hnr : 0 < n + H[i + 2].2 := by linarith [hpos _ (hH.1 (hmemH (i + 2) hi'))]
  have hle_p : (m + H[i].1) / (n + H[i].2) ≤ (m + H[i + 1].1) / (n + H[i + 1].2) := by
    have h := hopt H[i] (hmemH i (by omega))
    simpa only [add_comm] using h
  have hle_r : (m + H[i + 2].1) / (n + H[i + 2].2) ≤ (m + H[i + 1].1) / (n + H[i + 1].2) := by
    have h := hopt H[i + 2] (hmemH (i + 2) hi')
    simpa only [add_comm] using h
  constructor
  · by_contra hlt
    push Not at hlt
    have hge := (hull_density_le_iff_le_bound hqr hnq hnr).mpr (le_of_lt hlt)
    have hstrict : (m + H[i + 1].1) / (n + H[i + 1].2) < (m + H[i + 2].1) / (n + H[i + 2].2) := by
      have hdiff : 0 < H[i + 2].2 - H[i + 1].2 := by linarith
      rw [div_lt_div_iff₀ hnq hnr]
      unfold invSlope hullBias at hlt
      have hrhs : n * ((H[i + 2].1 - H[i + 1].1) / (H[i + 2].2 - H[i + 1].2)) +
          (H[i + 2].1 * H[i + 1].2 - H[i + 1].1 * H[i + 2].2) / (H[i + 2].2 - H[i + 1].2) =
          (n * (H[i + 2].1 - H[i + 1].1) +
            (H[i + 2].1 * H[i + 1].2 - H[i + 1].1 * H[i + 2].2)) / (H[i + 2].2 - H[i + 1].2) := by
        field_simp [ne_of_gt hdiff]
      rw [hrhs, lt_div_iff₀ hdiff] at hlt
      nlinarith
    linarith
  · exact (hull_density_le_iff_le_bound hpq hnp hnq).mp hle_p

/-- **Converse unimodality / binary-search optimality (`main.tex:560`)**:
on any `IsLowerRightChain L` with `0 ≤ p.2` and `0 < n + p.2` (`n ≥ 0`), if index `k` satisfies
the left and right threshold tests, then `L[k]` globally maximizes `(m + p.1) / (n + p.2)` over
every point `p ∈ L`. -/
theorem isOptimal_of_hull_bounds {L : List (ℝ × ℝ)} (hL : IsLowerRightChain L)
    {m n : ℝ} (hn : 0 ≤ n) (hnonneg : ∀ p ∈ L, 0 ≤ p.2) (hden : ∀ p ∈ L, 0 < n + p.2)
    {k : ℕ} (hk : k < L.length)
    (hleft : ∀ (hk0 : 0 < k),
      m ≤ n * invSlope L[k - 1] L[k] + hullBias L[k - 1] L[k])
    (hright : ∀ (hk1 : k + 1 < L.length),
      n * invSlope L[k] L[k + 1] + hullBias L[k] L[k + 1] ≤ m) :
    ∀ p ∈ L, (m + p.1) / (n + p.2) ≤ (m + L[k].1) / (n + L[k].2) := by
  have hstep_dec : ∀ i (hi : i + 2 < L.length),
      n * invSlope L[i + 1] L[i + 2] + hullBias L[i + 1] L[i + 2] ≤
      n * invSlope L[i] L[i + 1] + hullBias L[i] L[i + 1] := fun i hi ↦
    bound_decreasing
      (List.pairwise_iff_getElem.mp hL.1 i (i + 1) (by omega) (by omega) (by omega)).2
      (List.pairwise_iff_getElem.mp hL.1 (i + 1) (i + 2) (by omega) hi (by omega)).2
      (hnonneg _ (List.getElem_mem (by omega)))
      (le_of_lt (hL.2 i hi)) hn
  have hmono_dec : ∀ a b (hab : a ≤ b) (hb : b + 1 < L.length),
      n * invSlope L[b] L[b + 1] + hullBias L[b] L[b + 1] ≤
      n * invSlope L[a] L[a + 1] + hullBias L[a] L[a + 1] := by
    intro a b hab
    induction b with
    | zero =>
      intro _; have : a = 0 := by omega
      subst this; exact le_rfl
    | succ j ih =>
      intro hj
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact le_trans (hstep_dec j hj) (ih (Nat.le_of_lt_succ hlt) (by omega))
  -- Show `(m + L[j].1)/(n + L[j].2)` is increasing for `j ≤ k` and decreasing for `j ≥ k`.
  have hinc : ∀ j (hj : j ≤ k),
      (m + L[j].1) / (n + L[j].2) ≤ (m + L[k].1) / (n + L[k].2) := by
    intro j hj
    have hd : ∀ d (hd : j + d ≤ k),
        (m + L[j].1) / (n + L[j].2) ≤ (m + L[j + d].1) / (n + L[j + d].2) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ t ih =>
        intro ht
        have hstep_le : (m + L[j + t].1) / (n + L[j + t].2) ≤
            (m + L[j + t + 1].1) / (n + L[j + t + 1].2) := by
          have hk0 : 0 < k := by omega
          have hkm : k - 1 + 1 = k := by omega
          have hdec := hmono_dec (j + t) (k - 1) (by omega) (by omega)
          have hl := hleft hk0
          have hbound : m ≤ n * invSlope L[j + t] L[j + t + 1] +
              hullBias L[j + t] L[j + t + 1] := by
            have : n * invSlope L[k - 1] L[k] + hullBias L[k - 1] L[k] =
                n * invSlope L[k - 1] L[k - 1 + 1] + hullBias L[k - 1] L[k - 1 + 1] := by
              congr 2 <;> simp [hkm]
            linarith
          exact (hull_density_le_iff_le_bound
            (List.pairwise_iff_getElem.mp hL.1 (j + t) (j + t + 1) (by omega) (by omega)
              (by omega)).2
            (hden _ (List.getElem_mem (by omega)))
            (hden _ (List.getElem_mem (by omega)))).mpr hbound
        exact le_trans (ih (by omega)) hstep_le
    simpa [Nat.add_sub_of_le hj] using hd (k - j) (by omega)
  have hdec_right : ∀ j (hj : k ≤ j) (hjlen : j < L.length),
      (m + L[j].1) / (n + L[j].2) ≤ (m + L[k].1) / (n + L[k].2) := by
    intro j hj hjlen
    have hd : ∀ d (hd : k + d < L.length),
        (m + L[k + d].1) / (n + L[k + d].2) ≤ (m + L[k].1) / (n + L[k].2) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ t ih =>
        intro ht
        have hstep_le : (m + L[k + t + 1].1) / (n + L[k + t + 1].2) ≤
            (m + L[k + t].1) / (n + L[k + t].2) := by
          have hdec := hmono_dec k (k + t) (by omega) (by omega)
          have hr := hright (by omega)
          have hbound : n * invSlope L[k + t] L[k + t + 1] +
              hullBias L[k + t] L[k + t + 1] ≤ m := le_trans hdec hr
          have hlt_y := (List.pairwise_iff_getElem.mp hL.1 (k + t) (k + t + 1) (by omega)
            (by omega) (by omega)).2
          have hden1 := hden _ (List.getElem_mem (by omega : k + t < L.length))
          have hden2 := hden _ (List.getElem_mem (by omega : k + t + 1 < L.length))
          have hdiff : 0 < L[k + t + 1].2 - L[k + t].2 := by linarith
          rw [div_le_div_iff₀ hden2 hden1]
          unfold invSlope hullBias at hbound
          have hrhs : n * ((L[k + t + 1].1 - L[k + t].1) / (L[k + t + 1].2 - L[k + t].2)) +
              (L[k + t + 1].1 * L[k + t].2 - L[k + t].1 * L[k + t + 1].2) /
                (L[k + t + 1].2 - L[k + t].2) =
              (n * (L[k + t + 1].1 - L[k + t].1) +
                (L[k + t + 1].1 * L[k + t].2 - L[k + t].1 * L[k + t + 1].2)) /
                (L[k + t + 1].2 - L[k + t].2) := by
            field_simp [ne_of_gt hdiff]
          rw [hrhs, div_le_iff₀ hdiff] at hbound
          nlinarith
        exact le_trans hstep_le (ih (by omega))
    simpa [Nat.add_sub_of_le hj] using hd (j - k) (by omega)
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  rcases le_total j k with hjk | hkj
  · exact hinc j hjk
  · exact hdec_right j hkj hj

end Papers.arxiv_2210_10583
