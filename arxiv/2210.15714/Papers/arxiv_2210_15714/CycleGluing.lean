module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.LowerBounds
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Skipping Edges and Edge Gluing on Simple Cycles

Formalizes skipping edges, `i`-non-skipping cycles, and the edge-gluing operator `glue_j` from
Section 6 (`main.tex:1701-1730`) of Gotlib and Kaufman, *List Agreement Expansion from Coboundary
Expansion* (`arXiv:2210.15714`), including the chordless gluing characterization and a concrete
chorded `6`-cycle counterexample.

## Main definitions

* `SimpleCycle.SkipsEdge`: shortest-path edge skipping (`main.tex:1701-1705`).
* `SimpleCycle.IsNonSkipping`: `i`-non-skipping cycles (`main.tex:1706-1709`).
* `SimpleCycle.glueEdgeOdd`: edge-gluing operator `glue_j(𝔽_{γ, k}^o)` (`main.tex:1710-1719`).

## Main results

* `SimpleCycle.isNonSkipping_one_iff_chordless`: `1`-non-skipping iff chordless.
* `SimpleCycle.glueEdgeOdd_isAgreeing_iff_of_chordless`: chordless gluing lemma
  (`main.tex:1720-1730`).
* `SimpleCycle.gluing_literal_false_with_chord`: chorded `6`-cycle counterexample.
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

namespace SimpleCycle

variable [DecidableEq V] {K : PureComplex V d}

/-- Repaired Definition (Section 6, `main.tex:1701-1705`):
an edge `{γ_a, γ_b}` skips the cycle edge `e_m = {γ_m, γ_{m+1}}` if `e_m` lies on a shortest path
between `γ_a` and `γ_b` along `γ` (repairing the missing `γ_{m+1}` in `main.tex:1704`). -/
abbrev SkipsEdge (γ : SimpleCycle K) (a b m : Fin γ.len) : Prop :=
  cycDist a b =
    min (cycDist a m + 1 + cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) m) b)
        (cycDist a (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) m) + 1 + cycDist m b)

/-- Characterization of `SkipsEdge` via cyclic shortest-path distance. -/
theorem skipsEdge_iff (γ : SimpleCycle K) (a b m : Fin γ.len) :
    γ.SkipsEdge a b m ↔
      cycDist a b =
        min (cycDist a m + 1 + cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) m) b)
            (cycDist a (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) m) + 1 + cycDist m b) :=
  Iff.rfl

/-- Definition (Section 6, `main.tex:1706-1709`):
a simple cycle `γ` is `i`-non-skipping if every edge `{γ_a, γ_b} ∈ K(1)` skips at most `i` cycle
edges. -/
@[expose]
def IsNonSkipping (γ : SimpleCycle K) (i : ℕ) : Prop :=
  ∀ a b : Fin γ.len, ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
    (Finset.univ.filter (fun m : Fin γ.len => γ.SkipsEdge a b m)).card ≤ i

/-- Helper: every cycle edge on the forward arc of length `r = (b - a) mod n` from `a` to `b`
(when `r = cycDist a b`) is skipped by `{γ_a, γ_b}`. -/
theorem cycDist_le_of_isNonSkipping (γ : SimpleCycle K) {i : ℕ}
    (hns : γ.IsNonSkipping i) {a b : Fin γ.len}
    (hedge : ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1) :
    cycDist a b ≤ i := by
  classical
  have hn := γ.hlen
  have hbound := hns a b hedge
  -- Pick the shorter directed arc between `a` and `b` (of length `r = cycDist a b`).
  -- Show that all `r` edges along that arc are skipped by `{a, b}`!
  have harc : ∀ u v : Fin γ.len,
      let r := (v.val + γ.len - u.val) % γ.len
      r = cycDist u v →
      r ≤ (Finset.univ.filter (fun m : Fin γ.len => γ.SkipsEdge u v m)).card := by
    intro u v r hr
    have hr_le : 2 * r ≤ γ.len := by
      have hsum : (v.val + γ.len - u.val) % γ.len + (u.val + γ.len - v.val) % γ.len =
          if u = v then 0 else γ.len := by
        by_cases huv : u = v
        · subst huv
          have h0 : (u.val + γ.len - u.val) % γ.len = 0 := by
            rw [Nat.add_sub_cancel_left]; exact Nat.mod_self _
          simp only [↓reduceIte, h0, add_zero]
        · simp only [huv, ↓reduceIte]
          have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
          by_cases hlt : u.val < v.val
          · have h1 : (v.val + γ.len - u.val) % γ.len = v.val - u.val := by
              conv_lhs => rw [show v.val + γ.len - u.val = γ.len + (v.val - u.val) by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            have h2 : (u.val + γ.len - v.val) % γ.len = u.val + γ.len - v.val :=
              Nat.mod_eq_of_lt (by omega)
            rw [h1, h2]; omega
          · have hgt : v.val < u.val := by omega
            have h1 : (v.val + γ.len - u.val) % γ.len = v.val + γ.len - u.val :=
              Nat.mod_eq_of_lt (by omega)
            have h2 : (u.val + γ.len - v.val) % γ.len = u.val - v.val := by
              conv_lhs => rw [show u.val + γ.len - v.val = γ.len + (u.val - v.val) by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h1, h2]; omega
      have hmin : r ≤ (u.val + γ.len - v.val) % γ.len := by
        rw [hr]; exact min_le_right _ _
      split_ifs at hsum <;> omega
    -- Map `t ∈ Fin r` to `m_t = ⟨(u.val + t) % γ.len, _⟩`; all `r` are distinct and skipped!
    let f : Fin r → Fin γ.len := fun t => ⟨(u.val + t.val) % γ.len, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro t₁ t₂ heq
      have hv := congrArg Fin.val heq
      simp only [f] at hv
      have hlt1 : t₁.val < γ.len := by omega
      have hlt2 : t₂.val < γ.len := by omega
      ext
      have hdiff : ∀ x y : ℕ, x < γ.len → y < γ.len →
          (u.val + x) % γ.len = (u.val + y) % γ.len → x = y := by
        intro x y hx hy hm
        by_cases hux : u.val + x < γ.len <;> by_cases huy : u.val + y < γ.len
        · rw [Nat.mod_eq_of_lt hux, Nat.mod_eq_of_lt huy] at hm; omega
        · rw [Nat.mod_eq_of_lt hux] at hm
          have h2 : (u.val + y) % γ.len = u.val + y - γ.len := by
            conv_lhs => rw [show u.val + y = γ.len + (u.val + y - γ.len) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h2] at hm; omega
        · rw [Nat.mod_eq_of_lt huy] at hm
          have h1 : (u.val + x) % γ.len = u.val + x - γ.len := by
            conv_lhs => rw [show u.val + x = γ.len + (u.val + x - γ.len) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at hm; omega
        · have h1 : (u.val + x) % γ.len = u.val + x - γ.len := by
            conv_lhs => rw [show u.val + x = γ.len + (u.val + x - γ.len) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          have h2 : (u.val + y) % γ.len = u.val + y - γ.len := by
            conv_lhs => rw [show u.val + y = γ.len + (u.val + y - γ.len) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [h1, h2] at hm; omega
      exact hdiff t₁.val t₂.val hlt1 hlt2 hv
    have hmod_step : ∀ (x : Fin γ.len) (s : ℕ), s ≤ γ.len / 2 →
        cycDist x ⟨(x.val + s) % γ.len, Nat.mod_lt _ (by omega)⟩ = s := by
      intro x s hs
      rw [cycDist_eq_min]
      have h1 : ((x.val + s) % γ.len + γ.len - x.val) % γ.len = s := by
        by_cases hlt : x.val + s < γ.len
        · rw [Nat.mod_eq_of_lt hlt]
          conv_lhs => rw [show x.val + s + γ.len - x.val = γ.len + s by omega]
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        · have hsub : (x.val + s) % γ.len = x.val + s - γ.len := by
            conv_lhs => rw [show x.val + s = γ.len + (x.val + s - γ.len) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          conv_lhs => rw [show x.val + s - γ.len + γ.len - x.val = s by omega]
          exact Nat.mod_eq_of_lt (by omega)
      have h2 : (x.val + γ.len - (x.val + s) % γ.len) % γ.len =
          if s = 0 then 0 else γ.len - s := by
        rcases Nat.eq_zero_or_pos s with rfl | hspos
        · simp only [add_zero, Nat.mod_eq_of_lt x.isLt, Nat.add_sub_cancel_left, Nat.mod_self,
            ↓reduceIte]
        · simp only [hspos.ne', ↓reduceIte]
          by_cases hlt : x.val + s < γ.len
          · rw [Nat.mod_eq_of_lt hlt]
            conv_lhs => rw [show x.val + γ.len - (x.val + s) = γ.len - s by omega]
            exact Nat.mod_eq_of_lt (by omega)
          · have hsub : (x.val + s) % γ.len = x.val + s - γ.len := by
              conv_lhs => rw [show x.val + s = γ.len + (x.val + s - γ.len) by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]
            conv_lhs => rw [show x.val + γ.len - (x.val + s - γ.len) = γ.len + (γ.len - s) by omega]
            rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      split_ifs <;> omega
    have hf_mem : ∀ t : Fin r,
        f t ∈ Finset.univ.filter (fun m : Fin γ.len => γ.SkipsEdge u v m) := by
      intro t
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      unfold SkipsEdge
      have hd1 : cycDist u (f t) = t.val := hmod_step u t.val (by omega)
      have hnext_eq : cycNext (by omega) (f t) =
          ⟨(u.val + (t.val + 1)) % γ.len, Nat.mod_lt _ (by omega)⟩ := by
        ext; simp only [cycNext_val, f]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hv_eq : v = ⟨((cycNext (by omega) (f t)).val + (r - 1 - t.val)) % γ.len,
          Nat.mod_lt _ (by omega)⟩ := by
        ext; rw [hnext_eq]; simp only []
        have hsum : ((u.val + (t.val + 1)) % γ.len + (r - 1 - t.val)) % γ.len =
            (u.val + r) % γ.len := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          congr 1; omega
        rw [hsum]
        have hur : (u.val + r) % γ.len = v.val := by
          simp only [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : u.val + (v.val + γ.len - u.val) = γ.len + v.val := by omega
          rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt v.isLt]
        exact hur.symm
      have hd2 : cycDist (cycNext (by omega) (f t)) v = r - 1 - t.val := by
        conv_lhs => arg 2; rw [hv_eq]
        exact hmod_step (cycNext (by omega) (f t)) (r - 1 - t.val) (by omega)
      have htri : ∀ x y z : Fin γ.len, cycDist x z ≤ cycDist x y + cycDist y z := by
        intro x y z
        have hstep_le : ∀ p q : Fin γ.len,
            ((q.val + γ.len - p.val) % γ.len) ≤
              ((y.val + γ.len - p.val) % γ.len) + ((q.val + γ.len - y.val) % γ.len) := by
          intro p q
          set d1 := (y.val + γ.len - p.val) % γ.len
          set d2 := (q.val + γ.len - y.val) % γ.len
          have hmod_eq : (d1 + d2) % γ.len = (q.val + γ.len - p.val) % γ.len := by
            simp only [d1, d2]
            rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
            have : (y.val + γ.len - p.val) + (q.val + γ.len - y.val) =
                γ.len + (q.val + γ.len - p.val) := by omega
            rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
          rw [← hmod_eq]
          exact Nat.mod_le _ _
        have hdist_le : ∀ p q : Fin γ.len,
            cycDist p q ≤ (q.val + γ.len - p.val) % γ.len := fun p q => min_le_left _ _
        have hdist_le' : ∀ p q : Fin γ.len,
            cycDist p q ≤ (p.val + γ.len - q.val) % γ.len := fun p q => min_le_right _ _
        simp only [cycDist_eq_min]
        rcases le_total ((y.val + γ.len - x.val) % γ.len) ((x.val + γ.len - y.val) % γ.len) with
          hxy | hxy <;>
        rcases le_total ((z.val + γ.len - y.val) % γ.len) ((y.val + γ.len - z.val) % γ.len) with
          hyz | hyz
        · rw [min_eq_left hxy, min_eq_left hyz]
          exact (min_le_left _ _).trans (hstep_le x z)
        · rw [min_eq_left hxy, min_eq_right hyz]
          set d1 := (y.val + γ.len - x.val) % γ.len
          set d2 := (y.val + γ.len - z.val) % γ.len
          by_cases h12 : d1 ≥ d2
          · have heq : (z.val + γ.len - x.val) % γ.len = d1 - d2 := by
              have hadd : (z.val + γ.len - x.val + d2) % γ.len = d1 := by
                simp only [d2]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : z.val + γ.len - x.val + (y.val + γ.len - z.val) =
                    γ.len + (y.val + γ.len - x.val) := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
              have hlt1 : d1 < γ.len := Nat.mod_lt _ (by omega)
              have : (z.val + γ.len - x.val) % γ.len < γ.len := Nat.mod_lt _ (by omega)
              have hmod2 : (((z.val + γ.len - x.val) % γ.len) + d2) % γ.len = d1 := by
                rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              by_cases hs : (z.val + γ.len - x.val) % γ.len + d2 < γ.len
              · rw [Nat.mod_eq_of_lt hs] at hmod2; omega
              · have : ((z.val + γ.len - x.val) % γ.len + d2) % γ.len =
                    (z.val + γ.len - x.val) % γ.len + d2 - γ.len := by
                  have hlt2 : d2 < γ.len := Nat.mod_lt _ (by omega)
                  have htmp : (z.val + γ.len - x.val) % γ.len + d2 =
                      γ.len + ((z.val + γ.len - x.val) % γ.len + d2 - γ.len) := by omega
                  conv_lhs => rw [htmp]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                rw [this] at hmod2; omega
            exact (min_le_left _ _).trans (by rw [heq]; omega)
          · have heq : (x.val + γ.len - z.val) % γ.len = d2 - d1 := by
              have hadd : (x.val + γ.len - z.val + d1) % γ.len = d2 := by
                simp only [d1]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : x.val + γ.len - z.val + (y.val + γ.len - x.val) =
                    γ.len + (y.val + γ.len - z.val) := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
              have hlt2 : d2 < γ.len := Nat.mod_lt _ (by omega)
              have : (x.val + γ.len - z.val) % γ.len < γ.len := Nat.mod_lt _ (by omega)
              have hmod2 : (((x.val + γ.len - z.val) % γ.len) + d1) % γ.len = d2 := by
                rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              by_cases hs : (x.val + γ.len - z.val) % γ.len + d1 < γ.len
              · rw [Nat.mod_eq_of_lt hs] at hmod2; omega
              · have : ((x.val + γ.len - z.val) % γ.len + d1) % γ.len =
                    (x.val + γ.len - z.val) % γ.len + d1 - γ.len := by
                  have hlt1 : d1 < γ.len := Nat.mod_lt _ (by omega)
                  have htmp : (x.val + γ.len - z.val) % γ.len + d1 =
                      γ.len + ((x.val + γ.len - z.val) % γ.len + d1 - γ.len) := by omega
                  conv_lhs => rw [htmp]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                rw [this] at hmod2; omega
            exact (min_le_right _ _).trans (by rw [heq]; omega)
        · rw [min_eq_right hxy, min_eq_left hyz]
          set d1 := (x.val + γ.len - y.val) % γ.len
          set d2 := (z.val + γ.len - y.val) % γ.len
          by_cases h12 : d1 ≥ d2
          · have heq : (x.val + γ.len - z.val) % γ.len = d1 - d2 := by
              have hadd : (x.val + γ.len - z.val + d2) % γ.len = d1 := by
                simp only [d2]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : x.val + γ.len - z.val + (z.val + γ.len - y.val) =
                    γ.len + (x.val + γ.len - y.val) := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
              have hlt1 : d1 < γ.len := Nat.mod_lt _ (by omega)
              have : (x.val + γ.len - z.val) % γ.len < γ.len := Nat.mod_lt _ (by omega)
              have hmod2 : (((x.val + γ.len - z.val) % γ.len) + d2) % γ.len = d1 := by
                rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              by_cases hs : (x.val + γ.len - z.val) % γ.len + d2 < γ.len
              · rw [Nat.mod_eq_of_lt hs] at hmod2; omega
              · have : ((x.val + γ.len - z.val) % γ.len + d2) % γ.len =
                    (x.val + γ.len - z.val) % γ.len + d2 - γ.len := by
                  have hlt2 : d2 < γ.len := Nat.mod_lt _ (by omega)
                  have htmp : (x.val + γ.len - z.val) % γ.len + d2 =
                      γ.len + ((x.val + γ.len - z.val) % γ.len + d2 - γ.len) := by omega
                  conv_lhs => rw [htmp]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                rw [this] at hmod2; omega
            exact (min_le_right _ _).trans (by rw [heq]; omega)
          · have heq : (z.val + γ.len - x.val) % γ.len = d2 - d1 := by
              have hadd : (z.val + γ.len - x.val + d1) % γ.len = d2 := by
                simp only [d1]
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : z.val + γ.len - x.val + (x.val + γ.len - y.val) =
                    γ.len + (z.val + γ.len - y.val) := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
              have hlt2 : d2 < γ.len := Nat.mod_lt _ (by omega)
              have : (z.val + γ.len - x.val) % γ.len < γ.len := Nat.mod_lt _ (by omega)
              have hmod2 : (((z.val + γ.len - x.val) % γ.len) + d1) % γ.len = d2 := by
                rwa [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              by_cases hs : (z.val + γ.len - x.val) % γ.len + d1 < γ.len
              · rw [Nat.mod_eq_of_lt hs] at hmod2; omega
              · have : ((z.val + γ.len - x.val) % γ.len + d1) % γ.len =
                    (z.val + γ.len - x.val) % γ.len + d1 - γ.len := by
                  have hlt1 : d1 < γ.len := Nat.mod_lt _ (by omega)
                  have htmp : (z.val + γ.len - x.val) % γ.len + d1 =
                      γ.len + ((z.val + γ.len - x.val) % γ.len + d1 - γ.len) := by omega
                  conv_lhs => rw [htmp]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
                rw [this] at hmod2; omega
            exact (min_le_left _ _).trans (by rw [heq]; omega)
        · rw [min_eq_right hxy, min_eq_right hyz]
          exact (min_le_right _ _).trans (by
            have h := hstep_le z x; linarith)
      have hge1 : cycDist u v ≤
          cycDist u (cycNext (by omega) (f t)) + 1 + cycDist (f t) v := by
        have h1 := htri u (cycNext (by omega) (f t)) v
        have h2 := htri (cycNext (by omega) (f t)) (f t) v
        have h3 : cycDist (cycNext (by omega) (f t)) (f t) = 1 := by
          rw [cycDist_comm]; exact cycDist_next γ.hlen (f t)
        omega
      rw [← hr, hd1, hd2]
      have hsum1 : t.val + 1 + (r - 1 - t.val) = r := by omega
      rw [hsum1, min_eq_left (by omega)]
    calc r = (Finset.univ : Finset (Fin r)).card := by simp
      _ = ((Finset.univ : Finset (Fin r)).image f).card :=
          (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.filter (fun m : Fin γ.len => γ.SkipsEdge u v m)).card :=
          Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hf_mem t)
  rcases le_total ((b.val + γ.len - a.val) % γ.len) ((a.val + γ.len - b.val) % γ.len) with hle | hle
  · have hr : (b.val + γ.len - a.val) % γ.len = cycDist a b := by
      rw [cycDist_eq_min]; exact (min_eq_left hle).symm
    exact (hr ▸ harc a b hr).trans hbound
  · have hr : (a.val + γ.len - b.val) % γ.len = cycDist b a := by
      rw [cycDist_eq_min]; exact (min_eq_left hle).symm
    have hedge' : ({γ.vertex b, γ.vertex a} : Finset V) ∈ K.facesOfDim 1 := by
      rwa [pair_comm]
    rw [cycDist_comm]
    exact (hr ▸ harc b a hr).trans (hns b a hedge')

/-- A simple cycle `γ` is `1`-non-skipping (chordless) iff every edge of `K(1)` between two
vertices of `γ` is a cycle edge (`cycDist a b = 1`). -/
theorem isNonSkipping_one_iff_chordless (γ : SimpleCycle K) :
    γ.IsNonSkipping 1 ↔
      ∀ a b : Fin γ.len, ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
        cycDist a b = 1 := by
  classical
  have hlen := γ.hlen
  constructor
  · intro hns a b hedge
    have hle := γ.cycDist_le_of_isNonSkipping hns hedge
    have hne : a ≠ b := by
      rintro rfl
      have hcard := ((K.mem_facesOfDim 1).mp hedge).2
      simp at hcard
    have hpos : 0 < cycDist a b := by
      rw [cycDist_eq_min]
      have h1 : 0 < (b.val + γ.len - a.val) % γ.len := by
        by_contra h0
        have hm : (b.val + γ.len - a.val) % γ.len = 0 := by omega
        have hlt : b.val ≠ a.val := fun h => hne (Fin.ext h.symm)
        by_cases hcmp : a.val < b.val
        · have : (b.val + γ.len - a.val) % γ.len = b.val - a.val := by
            have h' : b.val + γ.len - a.val = γ.len + (b.val - a.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
      have h2 : 0 < (a.val + γ.len - b.val) % γ.len := by
        by_contra h0
        have hm : (a.val + γ.len - b.val) % γ.len = 0 := by omega
        have hlt : a.val ≠ b.val := fun h => hne (Fin.ext h)
        by_cases hcmp : b.val < a.val
        · have : (a.val + γ.len - b.val) % γ.len = a.val - b.val := by
            have h' : a.val + γ.len - b.val = γ.len + (a.val - b.val) := by omega
            rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hm; omega
      exact lt_min h1 h2
    omega
  · intro hch a b hedge
    have hd1 := hch a b hedge
    have hsub : Finset.univ.filter (fun m : Fin γ.len => γ.SkipsEdge a b m) ⊆
        {if cycNext (by omega) a = b then a else b} := by
      intro m hm
      have hskip := (mem_filter.mp hm).2
      unfold SkipsEdge at hskip
      rw [hd1] at hskip
      have hcases : (cycDist a m = 0 ∧ cycDist (cycNext (by omega) m) b = 0) ∨
          (cycDist a (cycNext (by omega) m) = 0 ∧ cycDist m b = 0) := by omega
      have hzero : ∀ x y : Fin γ.len, cycDist x y = 0 → x = y := by
        intro x y h0
        by_contra hne
        have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
        rw [cycDist_eq_min] at h0
        have hlt1 : 0 < (y.val + γ.len - x.val) % γ.len := by
          by_cases hcmp : x.val < y.val
          · have : (y.val + γ.len - x.val) % γ.len = y.val - x.val := by
              have h' : y.val + γ.len - x.val = γ.len + (y.val - x.val) := by omega
              rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hlt2 : 0 < (x.val + γ.len - y.val) % γ.len := by
          by_cases hcmp : y.val < x.val
          · have : (x.val + γ.len - y.val) % γ.len = x.val - y.val := by
              have h' : x.val + γ.len - y.val = γ.len + (x.val - y.val) := by omega
              rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have := lt_min hlt1 hlt2
        omega
      rw [mem_singleton]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hma : a = m := hzero a m h1
        have hnb : cycNext (by omega) m = b := hzero _ b h2
        rw [← hma] at hnb
        simp [hnb, hma.symm]
      · have hna : a = cycNext (by omega) m := hzero _ _ h1
        have hmb : m = b := hzero m b h2
        have hnot : cycNext (by omega) a ≠ b := by
          intro hcon
          rw [hna, ← hmb] at hcon
          have hv := congrArg Fin.val hcon
          simp only [cycNext_val] at hv
          have hmod : (m.val + 2) % γ.len = m.val := by
            have htmp : ((m.val + 1) % γ.len + 1) % γ.len = (m.val + 2) % γ.len := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rwa [htmp] at hv
          have hlen := γ.hlen
          by_cases hlt : m.val + 2 < γ.len
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have h2 : (m.val + 2) % γ.len = m.val + 2 - γ.len := by
              conv_lhs => rw [show m.val + 2 = γ.len + (m.val + 2 - γ.len) by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h2] at hmod; omega
        simp [hnot, hmb]
    exact (Finset.card_le_card hsub).trans_eq (card_singleton _)

/-- Definition of gluing `glue_j(𝔽)` (Section 6, `main.tex:1710-1719`):
flips the parity of `sameColor` on `{γ_j, γ_{j+1}}` and every edge skipping `{γ_j, γ_{j+1}}`. -/
@[expose]
noncomputable def glueEdgeOdd (γ : SimpleCycle K) (j k : Fin γ.len) : ListAssignment V 2 :=
  γ.pairColors (fun a b =>
    let base := ({a, b} : Finset (Fin γ.len)) =
        {k, cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) k} ∨
      Even (cycDistCut (Nat.lt_of_lt_of_le (by decide) γ.hlen) k a b)
    if ({a, b} : Finset (Fin γ.len)) =
        {j, cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) j} then True
    else if γ.SkipsEdge a b j then ¬ base
    else base)

/-- Lemma (Section 6, `main.tex:1720-1730`), proved for all `1`-non-skipping (chordless) cycles:
for every `j ≠ k`, `𝔽_{γ, k}^o` is agreeing iff `glue_j(𝔽_{γ, k}^o)` is NOT agreeing. -/
theorem glueEdgeOdd_isAgreeing_iff_of_chordless (γ : SimpleCycle K)
    (hch : γ.IsNonSkipping 1) {j k : Fin γ.len} (hjk : j ≠ k) :
    IsAgreeingListAssignment K 1 2 (γ.coloringCandidateOdd k) ↔
      ¬ IsAgreeingListAssignment K 1 2 (γ.glueEdgeOdd j k) := by
  have hlen := γ.hlen
  have hsym : ∀ a b : Fin γ.len,
      (if ({a, b} : Finset (Fin γ.len)) = {j, cycNext (by omega) j} then True
        else if γ.SkipsEdge a b j then
          ¬ (({a, b} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k a b))
        else (({a, b} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k a b))) ↔
      (if ({b, a} : Finset (Fin γ.len)) = {j, cycNext (by omega) j} then True
        else if γ.SkipsEdge b a j then
          ¬ (({b, a} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k b a))
        else (({b, a} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k b a))) := by
    intro a b
    have hsk : γ.SkipsEdge a b j ↔ γ.SkipsEdge b a j := by
      unfold SkipsEdge
      rw [cycDist_comm a b, cycDist_comm a j, cycDist_comm (cycNext _ j) b,
        cycDist_comm a (cycNext _ j), cycDist_comm j b]
      have hmin :
          min (cycDist j a + 1 + cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) j))
              (cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) j) a + 1 + cycDist b j) =
          min (cycDist b j + 1 + cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) j) a)
              (cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) j) + 1 +
                cycDist j a) := by
        omega
      rw [hmin]
    have hpc : ({a, b} : Finset (Fin γ.len)) = {b, a} := pair_comm a b
    have hdc : cycDistCut (by omega) k a b = cycDistCut (by omega) k b a :=
      cycDistCut_comm _ _ a b
    by_cases h1 : ({a, b} : Finset (Fin γ.len)) = {j, cycNext (by omega) j}
    · have h1' : ({b, a} : Finset (Fin γ.len)) = {j, cycNext (by omega) j} := hpc ▸ h1
      rw [ite_eq_left h1, ite_eq_left h1']
    · have h1' : ({b, a} : Finset (Fin γ.len)) ≠ {j, cycNext (by omega) j} := hpc ▸ h1
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : γ.SkipsEdge a b j
      · have h2' : γ.SkipsEdge b a j := hsk.mp h2
        rw [ite_eq_left h2, ite_eq_left h2', hpc, hdc]
      · have h2' : ¬ γ.SkipsEdge b a j := mt hsk.mpr h2
        rw [ite_eq_right h2, ite_eq_right h2', hpc, hdc]
  rw [γ.coloringCandidateOdd_isAgreeing_iff k, glueEdgeOdd, γ.pairColors_isAgreeing_iff hsym]
  -- Show `glueEdgeOdd j k` is agreeing iff `Even γ.len` (since `γ` has no chords, the ONLY edges
  -- on `γ` are `{i, next i}`, where `sameColor` is `True` at `i = j` and `i = k` and `False`
  -- else!).
  have hch_d := (γ.isNonSkipping_one_iff_chordless).mp hch
  have hedge_class : ∀ a b : Fin γ.len, ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
      b = cycNext (by omega) a ∨ a = cycNext (by omega) b := by
    intro a b hedge
    have hd1 := hch_d a b hedge
    rw [cycDist_eq_min] at hd1
    have h1 : (b.val + γ.len - a.val) % γ.len = 1 ∨ (a.val + γ.len - b.val) % γ.len = 1 := by
      rcases le_total ((b.val + γ.len - a.val) % γ.len) ((a.val + γ.len - b.val) % γ.len) with
        hle | hle
      · left; rwa [min_eq_left hle] at hd1
      · right; rwa [min_eq_right hle] at hd1
    rcases h1 with h | h
    · left; ext; simp only [cycNext_val]
      have : (a.val + (b.val + γ.len - a.val) % γ.len) % γ.len = b.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have htmp : a.val + (b.val + γ.len - a.val) = γ.len + b.val := by omega
        rw [htmp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt b.isLt]
      rw [h] at this; exact this.symm
    · right; ext; simp only [cycNext_val]
      have : (b.val + (a.val + γ.len - b.val) % γ.len) % γ.len = a.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have htmp : b.val + (a.val + γ.len - b.val) = γ.len + a.val := by omega
        rw [htmp, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
      rw [h] at this; exact this.symm
  have hpair_eq_iff : ∀ i m : Fin γ.len,
      ({i, cycNext (by omega) i} : Finset (Fin γ.len)) = {m, cycNext (by omega) m} ↔ i = m := by
    intro i m
    constructor
    · intro hpeq
      by_contra him
      have hi_m : i ∈ ({m, cycNext (by omega) m} : Finset (Fin γ.len)) :=
        hpeq ▸ mem_insert_self i _
      rcases mem_insert.mp hi_m with h1 | h2
      · exact him h1
      · have hi_eq : i = cycNext (by omega) m := mem_singleton.mp h2
        have hn_m : cycNext (by omega) i ∈ ({m, cycNext (by omega) m} : Finset (Fin γ.len)) :=
          hpeq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hn_m with hn1 | hn2
        · have hv := congrArg Fin.val hn1
          rw [hi_eq] at hv; simp only [cycNext_val] at hv
          have hmod : (m.val + 2) % γ.len = m.val := by
            have htmp : ((m.val + 1) % γ.len + 1) % γ.len = (m.val + 2) % γ.len := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            rwa [htmp] at hv
          have hlen := γ.hlen
          by_cases hlt : m.val + 2 < γ.len
          · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
          · have h2 : (m.val + 2) % γ.len = m.val + 2 - γ.len := by
              conv_lhs => rw [show m.val + 2 = γ.len + (m.val + 2 - γ.len) by omega]
              rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            rw [h2] at hmod; omega
        · exact cycNext_ne_self (by omega : 2 ≤ γ.len) i (mem_singleton.mp hn2 |>.trans hi_eq.symm)
    · rintro rfl; rfl
  have hskip_cycle_edge : ∀ i m : Fin γ.len, γ.SkipsEdge i (cycNext (by omega) i) m ↔ i = m := by
    intro i m
    constructor
    · intro hsk
      unfold SkipsEdge at hsk
      rw [cycDist_next γ.hlen i] at hsk
      have hzero : ∀ x y : Fin γ.len, cycDist x y = 0 → x = y := by
        intro x y h0
        by_contra hne
        have hne' : x.val ≠ y.val := fun h => hne (Fin.ext h)
        rw [cycDist_eq_min] at h0
        have hlt1 : 0 < (y.val + γ.len - x.val) % γ.len := by
          by_cases hcmp : x.val < y.val
          · have : (y.val + γ.len - x.val) % γ.len = y.val - x.val := by
              have h' : y.val + γ.len - x.val = γ.len + (y.val - x.val) := by omega
              rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hlt2 : 0 < (x.val + γ.len - y.val) % γ.len := by
          by_cases hcmp : y.val < x.val
          · have : (x.val + γ.len - y.val) % γ.len = x.val - y.val := by
              have h' : x.val + γ.len - y.val = γ.len + (x.val - y.val) := by omega
              rw [h', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        have := lt_min hlt1 hlt2
        omega
      have hcases : (cycDist i m = 0 ∧ cycDist (cycNext (by omega) m) (cycNext (by omega) i) = 0) ∨
          (cycDist i (cycNext (by omega) m) = 0 ∧ cycDist m (cycNext (by omega) i) = 0) := by omega
      rcases hcases with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hzero i m h1
      · have h1' := hzero _ _ h1
        have h2' := hzero _ _ h2
        have hpeq : ({i, cycNext (by omega) i} : Finset (Fin γ.len)) =
            {m, cycNext (by omega) m} := by
          rw [← h2', h1', pair_comm]
        exact (hpair_eq_iff i m).mp hpeq
    · rintro rfl
      unfold SkipsEdge
      rw [cycDist_next γ.hlen i, cycDist_self, cycDist_self]
      omega
  have hsame_edge : ∀ i : Fin γ.len,
      (if ({i, cycNext (by omega) i} : Finset (Fin γ.len)) = {j, cycNext (by omega) j} then True
        else if γ.SkipsEdge i (cycNext (by omega) i) j then
          ¬ (({i, cycNext (by omega) i} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k i (cycNext (by omega) i)))
        else (({i, cycNext (by omega) i} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
              Even (cycDistCut (by omega) k i (cycNext (by omega) i)))) ↔
      (i = j ∨ i = k) := by
    intro i
    simp only [hpair_eq_iff i j, hskip_cycle_edge i j, hpair_eq_iff i k]
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, false_or]
      by_cases hik : i = k
      · simp [hik]
      · simp only [hik, false_or]
        have hd1 : cycDistCut (by omega) k i (cycNext (by omega) i) = 1 := by
          rw [cycDistCut_eq_natAbs, cycPos_next_of_ne (by omega) hik]; omega
        rw [hd1]; decide
  -- Now prove the `∃ c` condition is equivalent to `Even γ.len`!
  have hglue_iff :
      (∃ c : Fin γ.len → ZMod 2,
        ∀ a b : Fin γ.len, a ≠ b → ({γ.vertex a, γ.vertex b} : Finset V) ∈ K.facesOfDim 1 →
          (c a = c b ↔
            if ({a, b} : Finset (Fin γ.len)) = {j, cycNext (by omega) j} then True
            else if γ.SkipsEdge a b j then
              ¬ (({a, b} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
                  Even (cycDistCut (by omega) k a b))
            else (({a, b} : Finset (Fin γ.len)) = {k, cycNext (by omega) k} ∨
                  Even (cycDistCut (by omega) k a b)))) ↔
      Even γ.len := by
    constructor
    · rintro ⟨c, hc⟩
      have hstep : ∀ i : Fin γ.len,
          c i + c (cycNext (by omega) i) = if i = j ∨ i = k then 0 else 1 := by
        intro i
        have hne := cycNext_ne_self (by omega : 2 ≤ γ.len) i
        have hiff := (hc i (cycNext (by omega) i) hne.symm (γ.edge_mem i)).trans (hsame_edge i)
        by_cases hjk_i : i = j ∨ i = k
        · simp only [hjk_i, ↓reduceIte]
          rw [hiff.mpr hjk_i]
          have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
          exact h2 _
        · simp only [hjk_i, ↓reduceIte]
          have hne_c : c i ≠ c (cycNext (by omega) i) := mt hiff.mp hjk_i
          have hadd : ∀ x y : ZMod 2, x ≠ y → x + y = 1 := by decide
          exact hadd _ _ hne_c
      have hsum : ∑ i : Fin γ.len, (c i + c (cycNext (by omega) i)) = 0 := by
        rw [Finset.sum_add_distrib]
        have hbij : ∑ i : Fin γ.len, c (cycNext (by omega) i) = ∑ i : Fin γ.len, c i := by
          refine Fintype.sum_equiv
            { toFun := cycNext (by omega)
              invFun := fun i => ⟨(i.val + γ.len - 1) % γ.len, Nat.mod_lt _ (by omega)⟩
              left_inv := fun i => by
                ext; simp only [cycNext_val]
                by_cases h1 : i.val + 1 < γ.len
                · rw [Nat.mod_eq_of_lt h1]
                  conv_lhs => rw [show i.val + 1 + γ.len - 1 = γ.len + i.val by omega]
                  rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
                · have : i.val + 1 = γ.len := by omega
                  rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : γ.len - 1 < γ.len)]
                  omega
              right_inv := fun i => by
                ext; simp only [cycNext_val]
                by_cases h0 : i.val = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : γ.len - 1 < γ.len)]
                  have : γ.len - 1 + 1 = γ.len := by omega
                  rw [this, Nat.mod_self]
                · have : (i.val + γ.len - 1) % γ.len = i.val - 1 := by
                    conv_lhs => rw [show i.val + γ.len - 1 = γ.len + (i.val - 1) by omega]
                    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                      Nat.mod_eq_of_lt (by omega)]
                  rw [this]
                  have : i.val - 1 + 1 = i.val := by omega
                  rw [this, Nat.mod_eq_of_lt i.isLt] }
            _ _ (fun _ => rfl)
        rw [hbij]
        have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
        exact h2 _
      rw [Finset.sum_congr rfl fun i _ => hstep i] at hsum
      have hsum2 : ∑ i : Fin γ.len, (if i = j ∨ i = k then (0 : ZMod 2) else 1) =
          ((γ.len - 2 : ℕ) : ZMod 2) := by
        have hite : ∑ i : Fin γ.len, (if i = j ∨ i = k then (0 : ZMod 2) else 1) =
            ∑ i : Fin γ.len, (if ¬ (i = j ∨ i = k) then (1 : ZMod 2) else 0) :=
          Finset.sum_congr rfl fun i _ => by by_cases h : i = j ∨ i = k <;> simp [h]
        have hfilt : Finset.univ.filter (fun i : Fin γ.len => ¬ (i = j ∨ i = k)) =
            (Finset.univ.erase j).erase k := by
          ext i; simp [mem_erase, not_or, and_comm]
        have hkm : k ∈ Finset.univ.erase j := mem_erase.mpr ⟨hjk.symm, mem_univ k⟩
        rw [hite, ← Finset.sum_filter, hfilt, Finset.sum_const, card_erase_of_mem hkm,
          card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.sub_sub]
      rw [hsum2] at hsum
      have hmod : (γ.len - 2) % 2 = 0 := by
        have := congrArg ZMod.val hsum
        simpa [ZMod.val_natCast] using this
      have := γ.hlen
      exact ⟨γ.len / 2, by omega⟩
    · intro heven
      -- Construct the explicit coloring `c i`: flip parity on every step except `j` and `k`!
      -- Specifically, `c i = (cycPos k i : ZMod 2) + (if cycPos k i ≤ cycPos k j then 0 else 1)`.
      let c : Fin γ.len → ZMod 2 := fun i =>
        (cycPos (by omega) k i : ZMod 2) +
          if cycPos (by omega) k i ≤ cycPos (by omega) k j then 0 else 1
      have hstep : ∀ i : Fin γ.len, (c i = c (cycNext (by omega) i)) ↔ (i = j ∨ i = k) := by
        intro i
        by_cases hik : i = k
        · subst hik
          have hpos_i : cycPos (by omega) i i = γ.len - 1 := cycPos_self (by omega) i
          have hpos_ni : cycPos (by omega) i (cycNext (by omega) i) = 0 := cycPos_next_self _ i
          have hjlt : cycPos (by omega) i j < γ.len - 1 := by
            have hle := cycPos_lt (by omega : 0 < γ.len) i j
            have hne : cycPos (by omega) i j ≠ γ.len - 1 := by
              intro h
              have heqj : j = i := by
                have hsub : (j.val + γ.len - (i.val + 1) % γ.len) % γ.len =
                    (i.val + γ.len - (i.val + 1) % γ.len) % γ.len := by
                  change cycPos (by omega) i j = cycPos (by omega) i i
                  rw [hpos_i]; exact h
                have hdiff : ∀ x y : Fin γ.len,
                    (x.val + γ.len - (i.val + 1) % γ.len) % γ.len =
                    (y.val + γ.len - (i.val + 1) % γ.len) % γ.len → x = y := by
                  intro x y heq
                  set s := (i.val + 1) % γ.len
                  have hs : s < γ.len := Nat.mod_lt _ (by omega)
                  have hx : ((x.val + γ.len - s) % γ.len + s) % γ.len = x.val := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    have : x.val + γ.len - s + s = γ.len + x.val := by omega
                    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                      Nat.mod_eq_of_lt x.isLt]
                  have hy : ((y.val + γ.len - s) % γ.len + s) % γ.len = y.val := by
                    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                    have : y.val + γ.len - s + s = γ.len + y.val := by omega
                    rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                      Nat.mod_eq_of_lt y.isLt]
                  ext; rw [← hx, ← hy, heq]
                exact hdiff j i hsub
              exact hjk heqj
            omega
          have hodd1 : Odd (γ.len - 1) := by obtain ⟨m, hm⟩ := heven; exact ⟨m - 1, by omega⟩
          have h1 : ((γ.len - 1 : ℕ) : ZMod 2) = 1 := by
            obtain ⟨m, hm⟩ := hodd1; rw [hm]; push_cast
            have h2 : ∀ x : ZMod 2, 2 * x + 1 = 1 := by decide
            exact h2 _
          simp only [c, hpos_i, hpos_ni, show ¬ (γ.len - 1 ≤ cycPos (by omega) i j) by omega,
            Nat.zero_le, ↓reduceIte, h1, Nat.cast_zero, add_zero, or_true, iff_true]
          decide
        · have hpn := cycPos_next_of_ne (by omega : 2 ≤ γ.len) hik
          by_cases hij : i = j
          · subst hij
            simp only [c, hpn, le_refl, show ¬ (cycPos (by omega) k i + 1 ≤ cycPos (by omega) k i)
              by omega, ↓reduceIte, Nat.cast_add, Nat.cast_one, add_zero, true_or, iff_true]
            have h2 : ∀ x : ZMod 2, x = x + 1 + 1 := by decide
            exact h2 _
          · have hne_pos : cycPos (by omega) k i ≠ cycPos (by omega) k j := by
              intro h
              set s := (k.val + 1) % γ.len
              have hs : s < γ.len := Nat.mod_lt _ (by omega)
              have hi' : ((i.val + γ.len - s) % γ.len + s) % γ.len = i.val := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : i.val + γ.len - s + s = γ.len + i.val := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt i.isLt]
              have hj' : ((j.val + γ.len - s) % γ.len + s) % γ.len = j.val := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                have : j.val + γ.len - s + s = γ.len + j.val := by omega
                rw [this, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
                  Nat.mod_eq_of_lt j.isLt]
              refine hij (Fin.ext ?_)
              rw [← hi', ← hj']
              exact congrArg (fun t => (t + s) % γ.len) h
            simp only [hij, hik, or_self, iff_false, c, hpn, Nat.cast_add, Nat.cast_one]
            by_cases hlt : cycPos (by omega) k i < cycPos (by omega) k j
            · simp only [show cycPos (by omega) k i ≤ cycPos (by omega) k j by omega,
                show cycPos (by omega) k i + 1 ≤ cycPos (by omega) k j by omega, ↓reduceIte,
                add_zero]
              have hne1 : ∀ x : ZMod 2, x ≠ x + 1 := by decide
              exact hne1 _
            · simp only [show ¬ (cycPos (by omega) k i ≤ cycPos (by omega) k j) by omega,
                show ¬ (cycPos (by omega) k i + 1 ≤ cycPos (by omega) k j) by omega, ↓reduceIte]
              have hne1 : ∀ x : ZMod 2, x + 1 ≠ x + 1 + 1 := by decide
              exact hne1 _
      refine ⟨c, fun a b _ hedge => ?_⟩
      rcases hedge_class a b hedge with rfl | rfl
      · exact (hstep a).trans (hsame_edge a).symm
      · rw [eq_comm, hsym]
        exact (hstep b).trans (hsame_edge b).symm
  rw [hglue_iff]
  exact Nat.not_even_iff_odd.symm

/-- Counterexample showing that Lemma `main.tex:1720` (`glue_j(𝔽_{γ, k}^o)` restores agreement on
even cycles) fails in general when `γ` has chords skipping `{γ_k, γ_{k+1}}`: on the `6`-cycle
`0-1-2-3-4-5-0` plus chord `{5, 1}`, for `k = 0` and `j = 3`, NEITHER `𝔽_{γ, 0}^o` NOR
`glue_3(𝔽_{γ, 0}^o)` is agreeing. -/
theorem gluing_literal_false_with_chord :
    ∃ (K : PureComplex (Fin 6) 1) (γ : SimpleCycle K) (j k : Fin γ.len),
      j ≠ k ∧
      ¬ IsAgreeingListAssignment K 1 2 (γ.coloringCandidateOdd k) ∧
      ¬ IsAgreeingListAssignment K 1 2 (γ.glueEdgeOdd j k) := by
  let edges : Finset (Finset (Fin 6)) :=
    {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}, {5, 0}, {5, 1}}
  let K : PureComplex (Fin 6) 1 :=
    { toComplex :=
        { faces := {σ : Finset (Fin 6) | σ.Nonempty ∧ ∃ e ∈ edges, σ ⊆ e}
          isRelLowerSet_faces := by
            rintro σ ⟨hne, e, he, hsub⟩
            exact ⟨hne, fun τ hτσ hτne => ⟨hτne, e, he, hτσ.trans hsub⟩⟩ }
      finite_faces := Set.toFinite _
      card_le := by
        rintro σ ⟨_, e, he, hsub⟩
        have hle := Finset.card_le_card hsub
        have hec : e.card = 2 := by
          simp only [edges, mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        omega
      exists_top_superset := by
        rintro σ ⟨_, e, he, hsub⟩
        have hec : e.card = 2 := by
          simp only [edges, mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨e, ⟨Finset.card_pos.mp (by omega), e, he, Subset.rfl⟩, hec, hsub⟩
      exists_top := ⟨{0, 1}, ⟨by simp, {0, 1}, by simp [edges], Subset.rfl⟩, by decide⟩ }
  let γ : SimpleCycle K :=
    { len := 6
      hlen := by omega
      vertex := id
      injective := Function.injective_id
      edge_mem := fun i => by
        refine (K.mem_facesOfDim 1).mpr ⟨⟨insert_nonempty _ _, ?_⟩,
          Finset.card_pair (cycNext_ne_self (by omega) i).symm⟩
        fin_cases i
        · exact ⟨{0, 1}, by simp [edges], by decide⟩
        · exact ⟨{1, 2}, by simp [edges], by decide⟩
        · exact ⟨{2, 3}, by simp [edges], by decide⟩
        · exact ⟨{3, 4}, by simp [edges], by decide⟩
        · exact ⟨{4, 5}, by simp [edges], by decide⟩
        · exact ⟨{5, 0}, by simp [edges], by decide⟩ }
  refine ⟨K, γ, 3, 0, by decide, ?_, ?_⟩
  · rw [γ.coloringCandidateOdd_isAgreeing_iff 0]
    decide
  · -- Show `γ.glueEdgeOdd 3 0` is NOT agreeing: along the 3-cycle `5 - 0 - 1 - 5`, none of the
    -- three edges `{5, 0}`, `{0, 1}`, `{5, 1}` skip `{3, 4}`! So `{5, 0}` requires `c 5 ≠ c 0`,
    -- `{0, 1}` requires `c 0 = c 1`, and `{5, 1}` requires `c 5 = c 1` (since `cycDistCut 0 5 1 =
    -- 4`
    -- is even!), contradiction!
    have hlen : 3 ≤ γ.len := γ.hlen
    have hsym : ∀ a b : Fin γ.len,
        (if ({a, b} : Finset (Fin γ.len)) = {3, cycNext (by omega) 3} then True
          else if γ.SkipsEdge a b 3 then
            ¬ (({a, b} : Finset (Fin γ.len)) = {0, cycNext (by omega) 0} ∨
                Even (cycDistCut (by omega) 0 a b))
          else (({a, b} : Finset (Fin γ.len)) = {0, cycNext (by omega) 0} ∨
                Even (cycDistCut (by omega) 0 a b))) ↔
        (if ({b, a} : Finset (Fin γ.len)) = {3, cycNext (by omega) 3} then True
          else if γ.SkipsEdge b a 3 then
            ¬ (({b, a} : Finset (Fin γ.len)) = {0, cycNext (by omega) 0} ∨
                Even (cycDistCut (by omega) 0 b a))
          else (({b, a} : Finset (Fin γ.len)) = {0, cycNext (by omega) 0} ∨
                Even (cycDistCut (by omega) 0 b a))) := by
      intro a b
      have hsk : γ.SkipsEdge a b 3 ↔ γ.SkipsEdge b a 3 := by
        unfold SkipsEdge
        rw [cycDist_comm a b, cycDist_comm a 3, cycDist_comm (cycNext _ 3) b,
          cycDist_comm a (cycNext _ 3), cycDist_comm 3 b]
        have hmin :
            min (cycDist 3 a + 1 + cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) 3))
                (cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) 3) a + 1 + cycDist b 3) =
            min (cycDist b 3 + 1 + cycDist (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) 3) a)
                (cycDist b (cycNext (Nat.lt_of_lt_of_le (by decide) γ.hlen) 3) + 1 +
                  cycDist 3 a) := by
          omega
        rw [hmin]
      have hpc : ({a, b} : Finset (Fin γ.len)) = {b, a} := pair_comm a b
      have hdc : cycDistCut (by omega) 0 a b = cycDistCut (by omega) 0 b a :=
        cycDistCut_comm _ _ a b
      by_cases h1 : ({a, b} : Finset (Fin γ.len)) = {3, cycNext (by omega) 3}
      · have h1' : ({b, a} : Finset (Fin γ.len)) = {3, cycNext (by omega) 3} := hpc ▸ h1
        rw [ite_eq_left h1, ite_eq_left h1']
      · have h1' : ({b, a} : Finset (Fin γ.len)) ≠ {3, cycNext (by omega) 3} := hpc ▸ h1
        rw [ite_eq_right h1, ite_eq_right h1']
        by_cases h2 : γ.SkipsEdge a b 3
        · have h2' : γ.SkipsEdge b a 3 := hsk.mp h2
          rw [ite_eq_left h2, ite_eq_left h2', hpc, hdc]
        · have h2' : ¬ γ.SkipsEdge b a 3 := mt hsk.mpr h2
          rw [ite_eq_right h2, ite_eq_right h2', hpc, hdc]
    rw [glueEdgeOdd, γ.pairColors_isAgreeing_iff hsym]
    rintro ⟨c, hc⟩
    have h50 : c 5 ≠ c 0 := by
      have h := hc 5 0 (by decide) ((K.mem_facesOfDim 1).mpr
        ⟨⟨by simp, {5, 0}, by simp [edges], Subset.rfl⟩, by decide⟩)
      intro heq
      have hiff := h.mp heq
      have h1 : ({(5 : Fin 6), 0} : Finset (Fin 6)) ≠ {3, cycNext (by decide) 3} := by decide
      have h2 : ¬ γ.SkipsEdge 5 0 3 := by
        simp only [skipsEdge_iff, cycDist_eq_min, cycNext_val]; decide
      have h3 : ({(5 : Fin 6), 0} : Finset (Fin 6)) ≠ {0, cycNext (by decide) 0} := by decide
      have h4 : ¬ Even (cycDistCut (by decide) 0 (5 : Fin 6) 0) := by
        simp only [cycDistCut_eq_natAbs, cycPos_eq_mod]; decide
      rw [ite_eq_right h1, ite_eq_right h2] at hiff
      exact hiff.elim h3 h4
    have h01 : c 0 = c 1 := by
      have h := hc 0 1 (by decide) ((K.mem_facesOfDim 1).mpr
        ⟨⟨by simp, {0, 1}, by simp [edges], Subset.rfl⟩, by decide⟩)
      apply h.mpr
      have h1 : ({(0 : Fin 6), 1} : Finset (Fin 6)) ≠ {3, cycNext (by decide) 3} := by decide
      have h2 : ¬ γ.SkipsEdge 0 1 3 := by
        simp only [skipsEdge_iff, cycDist_eq_min, cycNext_val]; decide
      have h3 : ({(0 : Fin 6), 1} : Finset (Fin 6)) = {0, cycNext (by decide) 0} := by decide
      rw [ite_eq_right h1, ite_eq_right h2]
      exact Or.inl h3
    have h51 : c 5 = c 1 := by
      have h := hc 5 1 (by decide) ((K.mem_facesOfDim 1).mpr
        ⟨⟨by simp, {5, 1}, by simp [edges], Subset.rfl⟩, by decide⟩)
      apply h.mpr
      have h1 : ({(5 : Fin 6), 1} : Finset (Fin 6)) ≠ {3, cycNext (by decide) 3} := by decide
      have h2 : ¬ γ.SkipsEdge 5 1 3 := by
        simp only [skipsEdge_iff, cycDist_eq_min, cycNext_val]; decide
      have h4 : Even (cycDistCut (by decide) 0 (5 : Fin 6) 1) := by
        simp only [cycDistCut_eq_natAbs, cycPos_eq_mod]; decide
      rw [ite_eq_right h1, ite_eq_right h2]
      exact Or.inr h4
    exact h50 (h51.trans h01.symm)

end SimpleCycle

end Papers.arxiv_2210_15714
