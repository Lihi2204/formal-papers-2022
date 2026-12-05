module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.QuadtreePatchWalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal 1D Wall Patching and Single-Bridge Snapping on the Grid Multigraph

Proves `patch_vBridges`, `patch_hBridges`, `snap_vBridge`, and `snap_hBridge` on top of
`QuadtreePatchWalls`:

- `patch_vBridges` / `patch_hBridges`: replace any ordered list of `c ≥ 1` vertical/horizontal
  bridges on a grid line by `1` (odd `c`) or `2` (even `c`) bridges at the extreme crossing,
  preserving even degrees, grid validity, and connectivity at cost `≤ 4 * (maxCoord - minCoord)`,
  with `0` cost and `0` orthogonal bridges when `maxCoord = minCoord`.
- `snap_vBridge` / `snap_hBridge`: move a single bridge along a grid line at exact added cost
  `2 * |coord₂ - coord₁|`, adding orthogonal bridges only at grid corners between the endpoints.
-/

public section

namespace Papers.arxiv_2209_05520

open Cslib.Algorithms.Lean.Euler

/-! ### Universal 1D Patching (`patch_vBridges`, `patch_hBridges`) and Snapping -/

/-- Builds an undirected alternating pairing `[(p₀, p₁), (p₂, p₃), ...]` of a list, used to fix
odd parities along a 1D wall patch. -/
private def pairEveryOther {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairEveryOther rest
  | _ => []

private theorem pairEveryOther_mem_ordered {l : List (ℕ × ℝ)}
    (hpw : l.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) :
    ∀ p ∈ pairEveryOther l, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
  match l with
  | [] => intro p hp; simp [pairEveryOther] at hp
  | [_] => intro p hp; simp [pairEveryOther] at hp
  | a :: b :: rest =>
    intro p hp
    simp only [pairEveryOther, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    · exact pairEveryOther_mem_ordered (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2 p hp'

private theorem pairEveryOther_sum_sub_le {l : List (ℕ × ℝ)} {yLo yHi : ℝ}
    (hpw : l.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (hlo : ∀ p ∈ l, yLo ≤ p.2) (hhi : ∀ p ∈ l, p.2 ≤ yHi) (hyl : yLo ≤ yHi) :
    ((pairEveryOther l).map fun p => p.2.2 - p.1.2).sum ≤ yHi - yLo := by
  match l with
  | [] => simp [pairEveryOther]; linarith
  | [_] => simp [pairEveryOther]; linarith
  | a :: b :: rest =>
    simp only [pairEveryOther, List.map_cons, List.sum_cons]
    have hab := (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
    have hpw_rest := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
    have hlo_rest : ∀ p ∈ rest, b.2 ≤ p.2 := fun p hp =>
      ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 p hp).2
    have hhi_rest : ∀ p ∈ rest, p.2 ≤ yHi := fun p hp =>
      hhi p (List.mem_cons_of_mem a (List.mem_cons_of_mem b hp))
    have hb_hi : b.2 ≤ yHi := hhi b (List.mem_cons_of_mem a List.mem_cons_self)
    have ha_lo : yLo ≤ a.2 := hlo a List.mem_cons_self
    have ih := pairEveryOther_sum_sub_le hpw_rest hlo_rest hhi_rest hb_hi
    linarith

private theorem consecutivePairs_mem_ordered {l : List (ℕ × ℝ)}
    (hpw : l.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) :
    ∀ p ∈ l.consecutivePairs, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
  induction l with
  | nil => intro p hp; simp [List.consecutivePairs] at hp
  | cons a as ih =>
    cases as with
    | nil => intro p hp; simp [List.consecutivePairs] at hp
    | cons b bs =>
      intro p hp
      have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
      rw [hcp, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact (List.pairwise_cons.mp hpw).1 b List.mem_cons_self
      · exact ih (List.pairwise_cons.mp hpw).2 p hp'

private theorem consecutivePairs_mem_endpoints {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.consecutivePairs) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [List.consecutivePairs] at hp
  | cons a as ih =>
    cases as with
    | nil => simp [List.consecutivePairs] at hp
    | cons b bs =>
      have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
      rw [hcp, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih hp'
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2⟩

private theorem pairEveryOther_mem_endpoints {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ pairEveryOther l) : p.1 ∈ l ∧ p.2 ∈ l := by
  match l with
  | [] => simp [pairEveryOther] at hp
  | [_] => simp [pairEveryOther] at hp
  | a :: b :: rest =>
    simp only [pairEveryOther, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem a List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := pairEveryOther_mem_endpoints hp'
      exact ⟨List.mem_cons_of_mem a (List.mem_cons_of_mem b h1),
        List.mem_cons_of_mem a (List.mem_cons_of_mem b h2)⟩

private theorem consecutivePairs_sum_sub {l : List (ℕ × ℝ)} (hne : l ≠ []) :
    (l.consecutivePairs.map fun p => p.2.2 - p.1.2).sum =
      (l.getLast hne).2 - (l.head hne).2 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [List.consecutivePairs]
    | cons b bs =>
      have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
      rw [hcp, List.map_cons, List.sum_cons, ih (List.cons_ne_nil b bs)]
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b bs)]
      ring

private theorem pairwise_dropLast {α : Type*} {R : α → α → Prop} {l : List α}
    (hpw : l.Pairwise R) : l.dropLast.Pairwise R := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases as with
    | nil => simp
    | cons b bs =>
      have hdl : (a :: b :: bs).dropLast = a :: (b :: bs).dropLast := rfl
      rw [hdl, List.pairwise_cons]
      refine ⟨fun x hx => (List.pairwise_cons.mp hpw).1 x (List.mem_of_mem_dropLast hx),
        ih (List.pairwise_cons.mp hpw).2⟩

private theorem pairEveryOther_sum_eq {α : Type*} [DecidableEq α]
    (f : (ℕ × ℝ) → α) (x : α) :
    ∀ (l : List (ℕ × ℝ)), l.length % 2 = 0 →
      ((pairEveryOther l).map fun p =>
        (if x = f p.1 then 1 else 0) + (if x = f p.2 then 1 else 0)).sum =
      (l.map fun p => if x = f p then 1 else 0).sum
  | [], _ => by simp [pairEveryOther]
  | [_], h => by simp at h
  | a :: b :: rest, hlen => by
    simp only [pairEveryOther, List.map_cons, List.sum_cons]
    have ih := pairEveryOther_sum_eq f x rest (by simp at hlen; omega)
    omega

/-- Total parity indicator `∑_{p ∈ pts} [x = f p]` mod 2 for the chain + alternating matching
construction on an ordered list `pts`. -/
private theorem wallPatch_edges_parity {α : Type*} [DecidableEq α]
    (f : (ℕ × ℝ) → α)
    (pathEdges : (ℕ × ℝ) → (ℕ × ℝ) → List (α × α))
    (hpath_par : ∀ a b x, a.1 ≤ b.1 → a.2 ≤ b.2 →
      Even (degree (pathEdges a b) x +
        (if x = f a then 1 else 0) + (if x = f b then 1 else 0))) :
    ∀ (pts : List (ℕ × ℝ)) (last : ℕ × ℝ),
      pts.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) →
      pts.getLast? = some last →
      let chain := pts.consecutivePairs.flatMap fun p => pathEdges p.1 p.2
      let matchPairs := match pts with
        | _ :: mid =>
          if pts.length % 2 = 1 then pairEveryOther mid
          else pairEveryOther mid.dropLast
        | [] => []
      let matchEdges := matchPairs.flatMap fun p => pathEdges p.1 p.2
      ∀ x, Even (degree (chain ++ matchEdges) x +
        (pts.map fun p => if x = f p then 1 else 0).sum +
        (if pts.length % 2 = 1 then if x = f last then 1 else 0 else 0)) := by
  have hflat : ∀ (ps : List ((ℕ × ℝ) × (ℕ × ℝ))) (x : α),
      (∀ p ∈ ps, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2) →
      Even (degree (ps.flatMap fun p => pathEdges p.1 p.2) x +
        (ps.map fun p => (if x = f p.1 then 1 else 0) + (if x = f p.2 then 1 else 0)).sum) := by
    intro ps x hord
    induction ps with
    | nil => simp [degree_nil]
    | cons p ps ih =>
      simp only [List.flatMap_cons, degree_append, List.map_cons, List.sum_cons]
      have hp := hord p List.mem_cons_self
      obtain ⟨k1, hk1⟩ := hpath_par p.1 p.2 x hp.1 hp.2
      obtain ⟨k2, hk2⟩ := ih fun q hq => hord q (List.mem_cons_of_mem p hq)
      exact ⟨k1 + k2, by omega⟩
  have hcon_sum : ∀ (l : List (ℕ × ℝ)) (a b : ℕ × ℝ) (x : α),
      l.head? = some a → l.getLast? = some b →
      Even ((l.consecutivePairs.map fun p =>
          (if x = f p.1 then 1 else 0) + (if x = f p.2 then 1 else 0)).sum +
        (if x = f a then 1 else 0) + (if x = f b then 1 else 0)) := by
    intro l
    induction l with
    | nil => intro a b x h; simp at h
    | cons u us ih =>
      intro a b x ha hb
      simp only [List.head?_cons, Option.some.injEq] at ha; subst ha
      cases us with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hb; subst hb
        have hcp : [u].consecutivePairs = [] := rfl
        rw [hcp, List.map_nil, List.sum_nil, zero_add]
        exact ⟨if x = f u then 1 else 0, by omega⟩
      | cons v vs =>
        have hcp : (u :: v :: vs).consecutivePairs = (u, v) :: (v :: vs).consecutivePairs := rfl
        rw [hcp, List.map_cons, List.sum_cons]
        dsimp only
        have hb' : (v :: vs).getLast? = some b := by simpa [List.getLast?_cons_cons] using hb
        have ih' := ih v b x rfl hb'
        rw [Nat.even_iff] at ih' ⊢
        omega
  intro pts last hpw hlast chain matchPairs matchEdges x
  cases pts with
  | nil => simp at hlast
  | cons a as =>
    have hkc := hflat ((a :: as).consecutivePairs) x (consecutivePairs_mem_ordered hpw)
    have hpw_as : as.Pairwise fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2 := (List.pairwise_cons.mp hpw).2
    have hmp_ord : ∀ p ∈ matchPairs, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
      dsimp only [matchPairs]
      split_ifs
      · exact pairEveryOther_mem_ordered hpw_as
      · exact pairEveryOther_mem_ordered (pairwise_dropLast hpw_as)
    have hkm := hflat matchPairs x hmp_ord
    have hkcs := hcon_sum (a :: as) a last x rfl hlast
    rw [degree_append]
    by_cases hodd : (a :: as).length % 2 = 1
    · have has_even : as.length % 2 = 0 := by simp at hodd; omega
      have hmp : matchPairs = pairEveryOther as := by
        dsimp only [matchPairs]; rw [ite_eq_left_of_eq_true _ _ (eq_true hodd)]
      have hms := pairEveryOther_sum_eq f x as has_even
      rw [hmp, hms] at hkm
      dsimp only [chain, matchEdges]
      rw [hmp]
      rw [Nat.even_iff] at hkc hkm hkcs ⊢
      simp only [hodd, ↓reduceIte, List.map_cons, List.sum_cons]
      omega
    · have has_odd : as.length % 2 = 1 := by simp at hodd; omega
      have hne : as ≠ [] := by intro h; rw [h] at has_odd; simp at has_odd
      have hdrop_eq : as = as.dropLast ++ [last] := by
        have hl : as.getLast? = some last := by
          cases as with
          | nil => exact absurd rfl hne
          | cons b bs => simpa [List.getLast?_cons_cons] using hlast
        have hgl : as.getLast hne = last := by
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl; exact hl
        rw [← hgl]; exact (List.dropLast_append_getLast hne).symm
      have hdl_even : as.dropLast.length % 2 = 0 := by rw [List.length_dropLast]; omega
      have hmp : matchPairs = pairEveryOther as.dropLast := by
        dsimp only [matchPairs]; rw [ite_eq_right_of_eq_false _ _ (eq_false hodd)]
      have hms := pairEveryOther_sum_eq f x as.dropLast hdl_even
      have hsum_as : (as.map fun p => if x = f p then 1 else 0).sum =
          (as.dropLast.map fun p => if x = f p then 1 else 0).sum +
          (if x = f last then 1 else 0) := by
        conv_lhs => rw [hdrop_eq]
        simp
      rw [hmp, hms] at hkm
      dsimp only [chain, matchEdges]
      rw [hmp]
      rw [Nat.even_iff] at hkc hkm hkcs ⊢
      simp only [hodd, ↓reduceIte, List.map_cons, List.sum_cons]
      omega

private theorem degree_sel_eq {α : Type*} [DecidableEq α]
    (fL fR : (ℕ × ℝ) → α) {sel : List (α × α)} {pts : List (ℕ × ℝ)}
    (hlen : sel.length = pts.length)
    (hsel : ∀ i (hi : i < pts.length),
      sel[i]'(hlen.symm ▸ hi) = (fL (pts[i]'hi), fR (pts[i]'hi)) ∨
      sel[i]'(hlen.symm ▸ hi) = (fR (pts[i]'hi), fL (pts[i]'hi))) (x : α) :
    degree sel x =
      (pts.map fun p => if x = fL p then 1 else 0).sum +
      (pts.map fun p => if x = fR p then 1 else 0).sum := by
  induction sel generalizing pts with
  | nil =>
    cases pts with
    | nil => simp [degree_nil]
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases pts with
    | nil => simp at hlen
    | cons p ps =>
      have h0 := hsel 0 (Nat.zero_lt_succ _)
      have htail := ih (Nat.succ.inj hlen) fun i hi =>
        hsel (i + 1) (Nat.succ_lt_succ hi)
      simp only [degree_cons, htail, List.map_cons, List.sum_cons]
      rcases h0 with h | h <;>
        (simp only [List.getElem_cons_zero] at h; rw [h]; simp only [ends]; omega)

private theorem sum_sel_zero {sel : List (GVert × GVert)} {pts : List (ℕ × ℝ)}
    (fL fR : (ℕ × ℝ) → GVert)
    (hlen : sel.length = pts.length)
    (hsel : ∀ i (hi : i < pts.length),
      sel[i]'(hlen.symm ▸ hi) = (fL (pts[i]'hi), fR (pts[i]'hi)) ∨
      sel[i]'(hlen.symm ▸ hi) = (fR (pts[i]'hi), fL (pts[i]'hi)))
    (hzero : ∀ p ∈ pts, gEdgeCost (fL p, fR p) = 0) :
    (sel.map gEdgeCost).sum = 0 := by
  induction sel generalizing pts with
  | nil => simp
  | cons e es ih =>
    cases pts with
    | nil => simp at hlen
    | cons p ps =>
      have h0 := hsel 0 (Nat.zero_lt_succ _)
      have htail := ih (Nat.succ.inj hlen)
        (fun i hi => hsel (i + 1) (Nat.succ_lt_succ hi))
        (fun q hq => hzero q (List.mem_cons_of_mem p hq))
      have hz0 := hzero p List.mem_cons_self
      simp only [List.map_cons, List.sum_cons, htail, add_zero]
      rcases h0 with h | h
      · simp only [List.getElem_cons_zero] at h; rw [h, hz0]
      · simp only [List.getElem_cons_zero] at h; rw [h]
        simpa [Prod.swap] using (gEdgeCost_swap (fL p, fR p)).trans hz0

private abbrev WallPatchInv [DecidableEq GVert] (L : ℕ) (H H' : List (GVert × GVert))
    (root : GVert) (budget : ℝ) (Q : Prop) : Prop :=
  (∀ x, Even (degree H' x)) ∧
  (∀ e ∈ H', IsValidGridEdge L e) ∧
  (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
    Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
  (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
  (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + budget ∧
  Q

/-- Shared multigraph surgery core for both `patch_vBridges` and `patch_hBridges`. -/
private theorem wallPatch_core [DecidableEq GVert] {L : ℕ}
    (fL fR : (ℕ × ℝ) → GVert)
    (vertsL vertsR : (ℕ × ℝ) → (ℕ × ℝ) → List GVert)
    (Pextra : GVert × GVert → Prop)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {sel rest : List (GVert × GVert)} (hperm : H.Perm (sel ++ rest))
    {pts : List (ℕ × ℝ)} (hne : pts ≠ [])
    (hlen : sel.length = pts.length)
    (hsel : ∀ i (hi : i < pts.length),
      sel[i]'(hlen.symm ▸ hi) = (fL (pts[i]'hi), fR (pts[i]'hi)) ∨
      sel[i]'(hlen.symm ▸ hi) = (fR (pts[i]'hi), fL (pts[i]'hi)))
    (hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (hzero : ∀ p ∈ pts, gEdgeCost (fL p, fR p) = 0)
    (hmax_valid : IsValidGridEdge L (fL (pts.getLast hne), fR (pts.getLast hne)))
    (hheadL : ∀ a b, a.1 ≤ b.1 → (vertsL a b).head? = some (fL a) ∧
      (vertsL a b).getLast? = some (fL b))
    (hheadR : ∀ a b, a.1 ≤ b.1 → (vertsR a b).head? = some (fR a) ∧
      (vertsR a b).getLast? = some (fR b))
    (hspecL : ∀ a b, a ∈ pts → b ∈ pts → a.1 ≤ b.1 → a.2 ≤ b.2 →
      ((vertsL a b).consecutivePairs.map gEdgeCost).sum = b.2 - a.2 ∧
      ∀ e ∈ (vertsL a b).consecutivePairs, IsValidGridEdge L e ∧ Pextra e)
    (hspecR : ∀ a b, a ∈ pts → b ∈ pts → a.1 ≤ b.1 → a.2 ≤ b.2 →
      ((vertsR a b).consecutivePairs.map gEdgeCost).sum = b.2 - a.2 ∧
      ∀ e ∈ (vertsR a b).consecutivePairs, IsValidGridEdge L e ∧ Pextra e) :
    let pMin := pts.head hne
    let pMax := pts.getLast hne
    let kBridge := if pts.length % 2 = 1 then 1 else 2
    ∃ H' : List (GVert × GVert),
      WallPatchInv L H H' root (4 * (pMax.2 - pMin.2))
        (∃ extra : List (GVert × GVert),
          H' = List.replicate kBridge (fL pMax, fR pMax) ++ extra ++ rest ∧
          ∀ e ∈ extra, Pextra e) := by
  classical
  intro pMin pMax kBridge
  let pathL : (ℕ × ℝ) → (ℕ × ℝ) → List (GVert × GVert) := fun a b => (vertsL a b).consecutivePairs
  let pathR : (ℕ × ℝ) → (ℕ × ℝ) → List (GVert × GVert) := fun a b => (vertsR a b).consecutivePairs
  let chainL := pts.consecutivePairs.flatMap fun p => pathL p.1 p.2
  let chainR := pts.consecutivePairs.flatMap fun p => pathR p.1 p.2
  let matchPairs := match pts with
    | _ :: mid => if pts.length % 2 = 1 then pairEveryOther mid else pairEveryOther mid.dropLast
    | [] => []
  let matchL := matchPairs.flatMap fun p => pathL p.1 p.2
  let matchR := matchPairs.flatMap fun p => pathR p.1 p.2
  let extra := (chainL ++ matchL) ++ (chainR ++ matchR)
  let newBridges := List.replicate kBridge (fL pMax, fR pMax)
  let H' := newBridges ++ extra ++ rest
  have hlast_eq : pts.getLast? = some pMax := List.getLast?_eq_some_getLast hne
  have hmp_mem : ∀ p ∈ matchPairs, p.1 ∈ pts ∧ p.2 ∈ pts ∧ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
    cases pts with
    | nil => exact absurd rfl hne
    | cons a as =>
      have hpw_as : as.Pairwise fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 := (List.pairwise_cons.mp hpw).2
      intro p hp
      dsimp only [matchPairs] at hp
      split_ifs at hp with hodd
      · obtain ⟨h1, h2⟩ := pairEveryOther_mem_endpoints hp
        obtain ⟨o1, o2⟩ := pairEveryOther_mem_ordered hpw_as p hp
        exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, o1, o2⟩
      · obtain ⟨h1, h2⟩ := pairEveryOther_mem_endpoints hp
        obtain ⟨o1, o2⟩ := pairEveryOther_mem_ordered (pairwise_dropLast hpw_as) p hp
        exact ⟨List.mem_cons_of_mem a (List.mem_of_mem_dropLast h1),
          List.mem_cons_of_mem a (List.mem_of_mem_dropLast h2), o1, o2⟩
  have hcon_mem : ∀ p ∈ pts.consecutivePairs,
      p.1 ∈ pts ∧ p.2 ∈ pts ∧ p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
    intro p hp
    obtain ⟨h1, h2⟩ := consecutivePairs_mem_endpoints hp
    obtain ⟨o1, o2⟩ := consecutivePairs_mem_ordered hpw p hp
    exact ⟨h1, h2, o1, o2⟩
  have hextra_spec : ∀ e ∈ extra, IsValidGridEdge L e ∧ Pextra e := by
    intro e he
    simp only [extra, List.mem_append, chainL, matchL, chainR, matchR, List.mem_flatMap] at he
    rcases he with (⟨p, hp, he'⟩ | ⟨p, hp, he'⟩) | (⟨p, hp, he'⟩ | ⟨p, hp, he'⟩)
    · obtain ⟨h1, h2, o1, o2⟩ := hcon_mem p hp; exact (hspecL p.1 p.2 h1 h2 o1 o2).2 e he'
    · obtain ⟨h1, h2, o1, o2⟩ := hmp_mem p hp; exact (hspecL p.1 p.2 h1 h2 o1 o2).2 e he'
    · obtain ⟨h1, h2, o1, o2⟩ := hcon_mem p hp; exact (hspecR p.1 p.2 h1 h2 o1 o2).2 e he'
    · obtain ⟨h1, h2, o1, o2⟩ := hmp_mem p hp; exact (hspecR p.1 p.2 h1 h2 o1 o2).2 e he'
  -- Chain connectivity in `H'` for all `p ∈ pts`.
  have hchain_connL : ∀ p ∈ pts,
      Relation.EqvGen (fun a b => (a, b) ∈ H') (fL p) (fL pMax) := by
    have hstep : ∀ q ∈ pts.consecutivePairs,
        Relation.EqvGen (fun a b => (a, b) ∈ H') (fL q.1) (fL q.2) := by
      intro q hq
      obtain ⟨_, _, o1, _⟩ := hcon_mem q hq
      obtain ⟨hh, hl⟩ := hheadL q.1 q.2 o1
      have hmem_last : fL q.2 ∈ vertsL q.1 q.2 := List.mem_of_getLast? hl
      have h1 := eqvGen_consecutivePairs_mem hh hmem_last
      have h2 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
        simp only [H', extra, chainL, pathL, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inr (Or.inl (Or.inl ⟨q, hq, huv⟩))))) h1
      exact Relation.EqvGen.symm _ _ h2
    have hwalk : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
        (∀ q ∈ l.consecutivePairs, Relation.EqvGen (fun a b => (a, b) ∈ H') (fL q.1) (fL q.2)) →
        ∀ p ∈ l, Relation.EqvGen (fun a b => (a, b) ∈ H') (fL p) (fL (l.getLast hl)) := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a as ih =>
        intro hl hst p hp
        cases as with
        | nil =>
          simp only [List.mem_singleton] at hp; subst hp
          exact Relation.EqvGen.refl _
        | cons b bs =>
          have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
          have hgl : (a :: b :: bs).getLast hl = (b :: bs).getLast (List.cons_ne_nil b bs) := rfl
          rw [hgl]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Relation.EqvGen.trans _ (fL b) _
              (hst (p, b) (by rw [hcp]; exact List.mem_cons_self))
              (ih (List.cons_ne_nil b bs)
                (fun q hq => hst q (by rw [hcp]; exact List.mem_cons_of_mem _ hq))
                b List.mem_cons_self)
          · exact ih (List.cons_ne_nil b bs)
              (fun q hq => hst q (by rw [hcp]; exact List.mem_cons_of_mem _ hq)) p hp'
    exact hwalk pts hne hstep
  have hchain_connR : ∀ p ∈ pts,
      Relation.EqvGen (fun a b => (a, b) ∈ H') (fR p) (fR pMax) := by
    have hstep : ∀ q ∈ pts.consecutivePairs,
        Relation.EqvGen (fun a b => (a, b) ∈ H') (fR q.1) (fR q.2) := by
      intro q hq
      obtain ⟨_, _, o1, _⟩ := hcon_mem q hq
      obtain ⟨hh, hl⟩ := hheadR q.1 q.2 o1
      have hmem_last : fR q.2 ∈ vertsR q.1 q.2 := List.mem_of_getLast? hl
      have h1 := eqvGen_consecutivePairs_mem hh hmem_last
      have h2 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
        simp only [H', extra, chainR, pathR, List.mem_append, List.mem_flatMap]
        exact Or.inl (Or.inr (Or.inr (Or.inl ⟨q, hq, huv⟩))))) h1
      exact Relation.EqvGen.symm _ _ h2
    have hwalk : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
        (∀ q ∈ l.consecutivePairs, Relation.EqvGen (fun a b => (a, b) ∈ H') (fR q.1) (fR q.2)) →
        ∀ p ∈ l, Relation.EqvGen (fun a b => (a, b) ∈ H') (fR p) (fR (l.getLast hl)) := by
      intro l
      induction l with
      | nil => intro hl; exact absurd rfl hl
      | cons a as ih =>
        intro hl hst p hp
        cases as with
        | nil =>
          simp only [List.mem_singleton] at hp; subst hp
          exact Relation.EqvGen.refl _
        | cons b bs =>
          have hcp : (a :: b :: bs).consecutivePairs = (a, b) :: (b :: bs).consecutivePairs := rfl
          have hgl : (a :: b :: bs).getLast hl = (b :: bs).getLast (List.cons_ne_nil b bs) := rfl
          rw [hgl]
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Relation.EqvGen.trans _ (fR b) _
              (hst (p, b) (by rw [hcp]; exact List.mem_cons_self))
              (ih (List.cons_ne_nil b bs)
                (fun q hq => hst q (by rw [hcp]; exact List.mem_cons_of_mem _ hq))
                b List.mem_cons_self)
          · exact ih (List.cons_ne_nil b bs)
              (fun q hq => hst q (by rw [hcp]; exact List.mem_cons_of_mem _ hq)) p hp'
    exact hwalk pts hne hstep
  have hbr_mem : (fL pMax, fR pMax) ∈ H' := by
    have hk_ne : kBridge ≠ 0 := by dsimp only [kBridge]; split_ifs <;> omega
    simp [H', newBridges, hk_ne]
  have hLR_conn : ∀ p ∈ pts, Relation.EqvGen (fun a b => (a, b) ∈ H') (fL p) (fR p) := by
    intro p hp
    exact Relation.EqvGen.trans _ (fL pMax) _ (hchain_connL p hp)
      (Relation.EqvGen.trans _ (fR pMax) _ (Relation.EqvGen.rel _ _ hbr_mem)
        (Relation.EqvGen.symm _ _ (hchain_connR p hp)))
  have hH_to_H' : ∀ u v, Relation.EqvGen (fun a b => (a, b) ∈ H) u v →
      Relation.EqvGen (fun a b => (a, b) ∈ H') u v := by
    intro u v huv
    refine eqvGen_mono (fun a b hab => ?_) huv
    have hab' := hperm.mem_iff.mp hab
    rcases List.mem_append.mp hab' with hsel_m | hrest_m
    · obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hsel_m
      have hi' : i < pts.length := hlen ▸ hi
      have hpi : pts[i]'hi' ∈ pts := List.getElem_mem hi'
      rcases hsel i hi' with h1 | h2
      · rw [heq] at h1
        have ha : a = fL (pts[i]'hi') := (Prod.mk.inj h1).1
        have hb : b = fR (pts[i]'hi') := (Prod.mk.inj h1).2
        rw [ha, hb]; exact hLR_conn _ hpi
      · rw [heq] at h2
        have ha : a = fR (pts[i]'hi') := (Prod.mk.inj h2).1
        have hb : b = fL (pts[i]'hi') := (Prod.mk.inj h2).2
        rw [ha, hb]; exact Relation.EqvGen.symm _ _ (hLR_conn _ hpi)
    · exact Relation.EqvGen.rel a b (List.mem_append_right _ hrest_m)
  have hfL_root : ∀ p ∈ pts, Relation.EqvGen (fun a b => (a, b) ∈ H') (fL p) root := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have he_mem : sel[i]'(hlen.symm ▸ hi) ∈ H :=
      hperm.mem_iff.mpr (List.mem_append_left _ (List.getElem_mem _))
    have hc := hH_to_H' _ _ (hconn _ he_mem)
    rcases hsel i hi with h1 | h2
    · rw [h1] at hc; exact hc
    · rw [h2] at hc
      exact Relation.EqvGen.trans _ (fR (pts[i]'hi)) _ (hLR_conn _ (List.getElem_mem hi)) hc
  refine ⟨H', ?_, ?_, ?_, ?_, ?_, extra, rfl, fun e he => (hextra_spec e he).2⟩
  · -- Even degrees
    intro x
    have hH_deg : degree H x = degree sel x + degree rest x := by
      rw [degree_perm hperm x, degree_append]
    have hsel_deg := degree_sel_eq fL fR hlen hsel x
    have hparL := wallPatch_edges_parity fL pathL (fun a b y h1 _ => by
      obtain ⟨hh, hl⟩ := hheadL a b h1; exact degree_consecutivePairs_parity hh hl y)
      pts pMax hpw hlast_eq x
    have hparR := wallPatch_edges_parity fR pathR (fun a b y h1 _ => by
      obtain ⟨hh, hl⟩ := hheadR a b h1; exact degree_consecutivePairs_parity hh hl y)
      pts pMax hpw hlast_eq x
    have hdeg_nb : degree newBridges x =
        kBridge * ((if x = fL pMax then 1 else 0) + (if x = fR pMax then 1 else 0)) := by
      dsimp only [newBridges, kBridge]
      by_cases hodd : pts.length % 2 = 1
      · simp only [hodd, ↓reduceIte]
        change degree [(fL pMax, fR pMax)] x = _
        simp only [degree_cons, degree_nil, ends]; omega
      · simp only [hodd, ↓reduceIte]
        change degree [(fL pMax, fR pMax), (fL pMax, fR pMax)] x = _
        simp only [degree_cons, degree_nil, ends]; omega
    have hdeg_H' : degree H' x =
        degree newBridges x + degree (chainL ++ matchL) x +
          degree (chainR ++ matchR) x + degree rest x := by
      simp only [H', extra, degree_append]; omega
    have hH_ev := heven x
    rw [Nat.even_iff] at hH_ev hparL hparR ⊢
    dsimp only [chainL, matchL, chainR, matchR, matchPairs, pathL, pathR, kBridge] at hdeg_nb
    dsimp only [chainL, matchL, chainR, matchR, matchPairs, pathL, pathR, kBridge] at hdeg_H'
    dsimp only [chainL, matchL, chainR, matchR, matchPairs, pathL, pathR, kBridge] at hparL hparR
    by_cases hodd : pts.length % 2 = 1
    · simp only [hodd, ↓reduceIte] at hdeg_nb hdeg_H' hparL hparR
      omega
    · simp only [hodd, ↓reduceIte] at hdeg_nb hdeg_H' hparL hparR
      omega
  · -- Valid grid edges
    intro e he
    simp only [H', List.mem_append] at he
    rcases he with (hnb | hex) | hrest
    · simp only [newBridges, List.mem_replicate] at hnb
      rw [hnb.2]; exact hmax_valid
    · exact (hextra_spec e hex).1
    · exact hvalid e (hperm.mem_iff.mpr (List.mem_append_right _ hrest))
  · -- Connectivity preservation
    intro x hx; exact hH_to_H' x root hx
  · -- Connectivity of all edges in `H'`
    intro e he
    simp only [H', List.mem_append] at he
    rcases he with (hnb | hex) | hrest
    · simp only [newBridges, List.mem_replicate] at hnb
      rw [hnb.2]; exact hfL_root pMax (List.getLast_mem hne)
    · simp only [extra, List.mem_append, chainL, matchL, chainR, matchR, List.mem_flatMap] at hex
      rcases hex with (⟨p, hp, he'⟩ | ⟨p, hp, he'⟩) | (⟨p, hp, he'⟩ | ⟨p, hp, he'⟩)
      · obtain ⟨h1, _, o1, _⟩ := hcon_mem p hp
        obtain ⟨hh, _⟩ := hheadL p.1 p.2 o1
        have hmem_v : e.1 ∈ vertsL p.1 p.2 := (consecutivePairs_mem_endpoints he').1
        have hconn1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
          simp only [H', extra, chainL, pathL, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inr (Or.inl (Or.inl ⟨p, hp, huv⟩)))))
          (eqvGen_consecutivePairs_mem hh hmem_v)
        exact Relation.EqvGen.trans _ (fL p.1) _ hconn1 (hfL_root p.1 h1)
      · obtain ⟨h1, _, o1, _⟩ := hmp_mem p hp
        obtain ⟨hh, _⟩ := hheadL p.1 p.2 o1
        have hmem_v : e.1 ∈ vertsL p.1 p.2 := (consecutivePairs_mem_endpoints he').1
        have hconn1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
          simp only [H', extra, matchL, pathL, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inr (Or.inl (Or.inr ⟨p, hp, huv⟩)))))
          (eqvGen_consecutivePairs_mem hh hmem_v)
        exact Relation.EqvGen.trans _ (fL p.1) _ hconn1 (hfL_root p.1 h1)
      · obtain ⟨h1, _, o1, _⟩ := hcon_mem p hp
        obtain ⟨hh, _⟩ := hheadR p.1 p.2 o1
        have hmem_v : e.1 ∈ vertsR p.1 p.2 := (consecutivePairs_mem_endpoints he').1
        have hconn1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
          simp only [H', extra, chainR, pathR, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inr (Or.inr (Or.inl ⟨p, hp, huv⟩)))))
          (eqvGen_consecutivePairs_mem hh hmem_v)
        exact Relation.EqvGen.trans _ (fR p.1) _ hconn1
          (Relation.EqvGen.trans _ (fL p.1) _ (Relation.EqvGen.symm _ _ (hLR_conn p.1 h1))
            (hfL_root p.1 h1))
      · obtain ⟨h1, _, o1, _⟩ := hmp_mem p hp
        obtain ⟨hh, _⟩ := hheadR p.1 p.2 o1
        have hmem_v : e.1 ∈ vertsR p.1 p.2 := (consecutivePairs_mem_endpoints he').1
        have hconn1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
          simp only [H', extra, matchR, pathR, List.mem_append, List.mem_flatMap]
          exact Or.inl (Or.inr (Or.inr (Or.inr ⟨p, hp, huv⟩)))))
          (eqvGen_consecutivePairs_mem hh hmem_v)
        exact Relation.EqvGen.trans _ (fR p.1) _ hconn1
          (Relation.EqvGen.trans _ (fL p.1) _ (Relation.EqvGen.symm _ _ (hLR_conn p.1 h1))
            (hfL_root p.1 h1))
    · exact hH_to_H' _ _ (hconn e (hperm.mem_iff.mpr (List.mem_append_right _ hrest)))
  · -- Cost bound
    have hH_cost : (H.map gEdgeCost).sum = (rest.map gEdgeCost).sum := by
      have hp := (hperm.map gEdgeCost).sum_eq
      rw [List.map_append, List.sum_append, sum_sel_zero fL fR hlen hsel hzero, zero_add] at hp
      exact hp
    have hnb_cost : (newBridges.map gEdgeCost).sum = 0 := by
      simp [newBridges, hzero pMax (List.getLast_mem hne)]
    have hflat_cost : ∀ (ps : List ((ℕ × ℝ) × (ℕ × ℝ)))
        (path : (ℕ × ℝ) → (ℕ × ℝ) → List (GVert × GVert)),
        (∀ p ∈ ps, ((path p.1 p.2).map gEdgeCost).sum = p.2.2 - p.1.2) →
        ((ps.flatMap fun p => path p.1 p.2).map gEdgeCost).sum =
          (ps.map fun p => p.2.2 - p.1.2).sum := by
      intro ps path hpc
      induction ps with
      | nil => simp
      | cons p ps ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons]
        rw [hpc p List.mem_cons_self, ih fun q hq => hpc q (List.mem_cons_of_mem p hq)]
    have hcL : (chainL.map gEdgeCost).sum = pMax.2 - pMin.2 := by
      rw [hflat_cost _ _ fun p hp => by
        obtain ⟨h1, h2, o1, o2⟩ := hcon_mem p hp; exact (hspecL p.1 p.2 h1 h2 o1 o2).1]
      exact consecutivePairs_sum_sub hne
    have hcR : (chainR.map gEdgeCost).sum = pMax.2 - pMin.2 := by
      rw [hflat_cost _ _ fun p hp => by
        obtain ⟨h1, h2, o1, o2⟩ := hcon_mem p hp; exact (hspecR p.1 p.2 h1 h2 o1 o2).1]
      exact consecutivePairs_sum_sub hne
    have hbounds_all : ∀ p ∈ pts, pMin.2 ≤ p.2 ∧ p.2 ≤ pMax.2 := by
      intro p hp
      have hlo : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
          l.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) →
          ∀ q ∈ l, (l.head hl).2 ≤ q.2 := by
        intro l hl hp' q hq
        cases l with
        | nil => exact absurd rfl hl
        | cons a as =>
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact le_refl _
          · exact ((List.pairwise_cons.mp hp').1 q hq').2
      have hhi : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
          l.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) →
          ∀ q ∈ l, q.2 ≤ (l.getLast hl).2 := by
        intro l
        induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons a as ih =>
          intro hl hp' q hq
          cases as with
          | nil => simp only [List.mem_singleton] at hq; subst hq; exact le_refl _
          | cons b bs =>
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ((List.pairwise_cons.mp hp').1 _
                (List.getLast_mem (List.cons_ne_nil b bs))).2
            · exact ih (List.cons_ne_nil b bs) (List.pairwise_cons.mp hp').2 q hq'
      exact ⟨hlo pts hne hpw p hp, hhi pts hne hpw p hp⟩
    have hmp_sum : (matchPairs.map fun p => p.2.2 - p.1.2).sum ≤ pMax.2 - pMin.2 := by
      have hminmax : pMin.2 ≤ pMax.2 := (hbounds_all pMax (List.getLast_mem hne)).1
      cases pts with
      | nil => exact absurd rfl hne
      | cons a as =>
        have hpw_as : as.Pairwise fun x y => x.1 ≤ y.1 ∧ x.2 ≤ y.2 := (List.pairwise_cons.mp hpw).2
        dsimp only [matchPairs]
        split_ifs
        · exact pairEveryOther_sum_sub_le hpw_as
            (fun q hq => (hbounds_all q (List.mem_cons_of_mem a hq)).1)
            (fun q hq => (hbounds_all q (List.mem_cons_of_mem a hq)).2) hminmax
        · exact pairEveryOther_sum_sub_le (pairwise_dropLast hpw_as)
            (fun q hq => (hbounds_all q (List.mem_cons_of_mem a (List.mem_of_mem_dropLast hq))).1)
            (fun q hq => (hbounds_all q (List.mem_cons_of_mem a (List.mem_of_mem_dropLast hq))).2)
            hminmax
    have hmL : (matchL.map gEdgeCost).sum ≤ pMax.2 - pMin.2 := by
      rw [hflat_cost _ _ fun p hp => by
        obtain ⟨h1, h2, o1, o2⟩ := hmp_mem p hp; exact (hspecL p.1 p.2 h1 h2 o1 o2).1]
      exact hmp_sum
    have hmR : (matchR.map gEdgeCost).sum ≤ pMax.2 - pMin.2 := by
      rw [hflat_cost _ _ fun p hp => by
        obtain ⟨h1, h2, o1, o2⟩ := hmp_mem p hp; exact (hspecR p.1 p.2 h1 h2 o1 o2).1]
      exact hmp_sum
    simp only [H', extra, List.map_append, List.sum_append, hnb_cost, hH_cost, hcL, hcR]
    linarith

/-- Universal 1D vertical patching lemma: replaces any list `sel` of `c ≥ 1` vertical bridges on
line `x = u` (`1 ≤ u < 2L`) by `1` (if `c` odd) or `2` (if `c` even) vertical bridges at the
topmost bridge position `(cyMax, yMax)` in `sel`, preserving even degrees, grid validity, and
connectivity at added cost `≤ 4 * (yMax - yMin)`. Every newly added `hBridge` lies at corner
`x = u` strictly between `cyMin` and `cyMax` (`0` cost and `0` new bridges when `yMin = yMax`). -/
theorem patch_vBridges {L u : ℕ} (hu1 : 1 ≤ u) [DecidableEq GVert] (hu2 : u < 2 * L)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {sel rest : List (GVert × GVert)} (hperm : H.Perm (sel ++ rest))
    {pts : List (ℕ × ℝ)} (hne : pts ≠ [])
    (hlen : sel.length = pts.length)
    (hsel : ∀ i (hi : i < pts.length),
      IsVBridgeAt u (pts[i]'hi).1 (pts[i]'hi).2 (sel[i]'(hlen.symm ▸ hi)))
    (hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (hpts_b : ∀ p ∈ pts, p.1 < 2 * L ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1) :
    let pMin := pts.head hne
    let pMax := pts.getLast hne
    let kBridge := if pts.length % 2 = 1 then 1 else 2
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge L e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (pMax.2 - pMin.2) ∧
      ∃ extra : List (GVert × GVert),
        H' = List.replicate kBridge (mkVBridge u pMax.1 pMax.2) ++ extra ++ rest ∧
        (∀ e ∈ extra, (∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e) ∧
          (e.1.cell = e.2.cell ∨
            ∃ cx' v', (cx' = u - 1 ∨ cx' = u) ∧ pMin.1 < v' ∧ v' ≤ pMax.1 ∧
              IsHBridgeAt cx' v' (u : ℝ) e)) := by
  have hcast_u : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by rw [Nat.cast_sub hu1]; simp
  have hsxL : ((⟨1, by omega⟩ : Fin 4).1 = 1 ∧ (u : ℝ) = ((u - 1 : ℕ) : ℝ) + 1) ∨
      ((⟨1, by omega⟩ : Fin 4).1 = 3 ∧ (u : ℝ) = ((u - 1 : ℕ) : ℝ)) := Or.inl ⟨rfl, hcast_u.symm⟩
  have hsxR : ((⟨3, by omega⟩ : Fin 4).1 = 1 ∧ (u : ℝ) = (u : ℝ) + 1) ∨
      ((⟨3, by omega⟩ : Fin 4).1 = 3 ∧ (u : ℝ) = (u : ℝ)) := Or.inr ⟨rfl, rfl⟩
  have hpts_c : ∀ p ∈ pts, (pts.head hne).1 ≤ p.1 ∧ p.1 ≤ (pts.getLast hne).1 := by
    intro p hp
    constructor
    · cases pts with
      | nil => exact absurd rfl hne
      | cons a as =>
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_refl _
        · exact ((List.pairwise_cons.mp hpw).1 p hp').1
    · have hhi : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
          l.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) →
          ∀ q ∈ l, q.1 ≤ (l.getLast hl).1 := by
        intro l
        induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons a as ih =>
          intro hl hp' q hq
          cases as with
          | nil => simp only [List.mem_singleton] at hq; subst hq; exact le_refl _
          | cons b bs =>
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ((List.pairwise_cons.mp hp').1 _
                (List.getLast_mem (List.cons_ne_nil b bs))).1
            · exact ih (List.cons_ne_nil b bs) (List.pairwise_cons.mp hp').2 q hq'
      exact hhi pts hne hpw p hp
  have hmax_b := hpts_b (pts.getLast hne) (List.getLast_mem hne)
  exact wallPatch_core
    (fun p => GVert.port (u - 1) p.1 ⟨1, by omega⟩ p.2)
    (fun p => GVert.port u p.1 ⟨3, by omega⟩ p.2)
    (fun a b => vSideVerts (u - 1) ⟨1, by omega⟩ (u : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun a b => vSideVerts u ⟨3, by omega⟩ (u : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun e => (∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ cx' v', (cx' = u - 1 ∨ cx' = u) ∧ (pts.head hne).1 < v' ∧ v' ≤ (pts.getLast hne).1 ∧
          IsHBridgeAt cx' v' (u : ℝ) e))
    heven hvalid hconn hperm hne hlen
    (fun i hi => (hsel i hi).2) hpw
    (fun p _ => gEdgeCost_vBridge hu1 p.2)
    ⟨⟨by omega, hmax_b.1, by simp [hmax_b.2.1, hmax_b.2.2]⟩,
     ⟨hu2, hmax_b.1, by simp [hmax_b.2.1, hmax_b.2.2]⟩,
     Or.inr (Or.inl ⟨u, (pts.getLast hne).1, (pts.getLast hne).2, hu1, Or.inl rfl⟩)⟩
    (fun a b h => by
      have := vSideVerts_head_last (u - 1) ⟨1, by omega⟩ (u : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b h => by
      have := vSideVerts_head_last u ⟨3, by omega⟩ (u : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b ha hb h1 h2 => by
      have ha_b := hpts_b a ha; have hb_b := hpts_b b hb
      have ha_c := hpts_c a ha; have hb_c := hpts_c b hb
      obtain ⟨hcost, hedges⟩ := vSideVerts_spec (L := L) (by omega) hsxL
        (cy₁ := a.1) (d := b.1 - a.1) (y₁ := a.2) (y₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnv, hcell⟩ := hedges e he
      refine ⟨hv, hnv, ?_⟩
      rcases hcell with hc | ⟨v', hv1, hv2, hhb⟩
      · exact Or.inl hc
      · exact Or.inr ⟨u - 1, v', Or.inl rfl, by omega, by omega, hhb⟩)
    (fun a b ha hb h1 h2 => by
      have ha_b := hpts_b a ha; have hb_b := hpts_b b hb
      have ha_c := hpts_c a ha; have hb_c := hpts_c b hb
      obtain ⟨hcost, hedges⟩ := vSideVerts_spec (L := L) hu2 hsxR
        (cy₁ := a.1) (d := b.1 - a.1) (y₁ := a.2) (y₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnv, hcell⟩ := hedges e he
      refine ⟨hv, hnv, ?_⟩
      rcases hcell with hc | ⟨v', hv1, hv2, hhb⟩
      · exact Or.inl hc
      · exact Or.inr ⟨u, v', Or.inr rfl, by omega, by omega, hhb⟩)

/-- Universal 1D horizontal patching lemma: symmetric counterpart of `patch_vBridges` for
horizontal bridges on line `y = v` (`1 ≤ v < 2L`). -/
theorem patch_hBridges {L v : ℕ} (hv1 : 1 ≤ v) [DecidableEq GVert] (hv2 : v < 2 * L)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {sel rest : List (GVert × GVert)} (hperm : H.Perm (sel ++ rest))
    {pts : List (ℕ × ℝ)} (hne : pts ≠ [])
    (hlen : sel.length = pts.length)
    (hsel : ∀ i (hi : i < pts.length),
      IsHBridgeAt (pts[i]'hi).1 v (pts[i]'hi).2 (sel[i]'(hlen.symm ▸ hi)))
    (hpw : pts.Pairwise fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2)
    (hpts_b : ∀ p ∈ pts, p.1 < 2 * L ∧ (p.1 : ℝ) ≤ p.2 ∧ p.2 ≤ (p.1 : ℝ) + 1) :
    let pMin := pts.head hne
    let pMax := pts.getLast hne
    let kBridge := if pts.length % 2 = 1 then 1 else 2
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge L e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum ≤ (H.map gEdgeCost).sum + 4 * (pMax.2 - pMin.2) ∧
      ∃ extra : List (GVert × GVert),
        H' = List.replicate kBridge (mkHBridge pMax.1 v pMax.2) ++ extra ++ rest ∧
        (∀ e ∈ extra, (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
          (e.1.cell = e.2.cell ∨
            ∃ u' cy', (cy' = v - 1 ∨ cy' = v) ∧ pMin.1 < u' ∧ u' ≤ pMax.1 ∧
              IsVBridgeAt u' cy' (v : ℝ) e)) := by
  have hcast_v : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by rw [Nat.cast_sub hv1]; simp
  have hsyB : ((⟨2, by omega⟩ : Fin 4).1 = 2 ∧ (v : ℝ) = ((v - 1 : ℕ) : ℝ) + 1) ∨
      ((⟨2, by omega⟩ : Fin 4).1 = 0 ∧ (v : ℝ) = ((v - 1 : ℕ) : ℝ)) := Or.inl ⟨rfl, hcast_v.symm⟩
  have hsyT : ((⟨0, by omega⟩ : Fin 4).1 = 2 ∧ (v : ℝ) = (v : ℝ) + 1) ∨
      ((⟨0, by omega⟩ : Fin 4).1 = 0 ∧ (v : ℝ) = (v : ℝ)) := Or.inr ⟨rfl, rfl⟩
  have hpts_c : ∀ p ∈ pts, (pts.head hne).1 ≤ p.1 ∧ p.1 ≤ (pts.getLast hne).1 := by
    intro p hp
    constructor
    · cases pts with
      | nil => exact absurd rfl hne
      | cons a as =>
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact le_refl _
        · exact ((List.pairwise_cons.mp hpw).1 p hp').1
    · have hhi : ∀ (l : List (ℕ × ℝ)) (hl : l ≠ []),
          l.Pairwise (fun a b => a.1 ≤ b.1 ∧ a.2 ≤ b.2) →
          ∀ q ∈ l, q.1 ≤ (l.getLast hl).1 := by
        intro l
        induction l with
        | nil => intro hl; exact absurd rfl hl
        | cons a as ih =>
          intro hl hp' q hq
          cases as with
          | nil => simp only [List.mem_singleton] at hq; subst hq; exact le_refl _
          | cons b bs =>
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ((List.pairwise_cons.mp hp').1 _
                (List.getLast_mem (List.cons_ne_nil b bs))).1
            · exact ih (List.cons_ne_nil b bs) (List.pairwise_cons.mp hp').2 q hq'
      exact hhi pts hne hpw p hp
  have hmax_b := hpts_b (pts.getLast hne) (List.getLast_mem hne)
  exact wallPatch_core
    (fun p => GVert.port p.1 (v - 1) ⟨2, by omega⟩ p.2)
    (fun p => GVert.port p.1 v ⟨0, by omega⟩ p.2)
    (fun a b => hSideVerts (v - 1) ⟨2, by omega⟩ (v : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun a b => hSideVerts v ⟨0, by omega⟩ (v : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun e => (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ u' cy', (cy' = v - 1 ∨ cy' = v) ∧ (pts.head hne).1 < u' ∧ u' ≤ (pts.getLast hne).1 ∧
          IsVBridgeAt u' cy' (v : ℝ) e))
    heven hvalid hconn hperm hne hlen
    (fun i hi => (hsel i hi).2) hpw
    (fun p _ => gEdgeCost_hBridge hv1 p.2)
    ⟨⟨hmax_b.1, by omega, by simp [hmax_b.2.1, hmax_b.2.2]⟩,
     ⟨hmax_b.1, hv2, by simp [hmax_b.2.1, hmax_b.2.2]⟩,
     Or.inr (Or.inr ⟨(pts.getLast hne).1, v, (pts.getLast hne).2, hv1, Or.inl rfl⟩)⟩
    (fun a b h => by
      have := hSideVerts_head_last (v - 1) ⟨2, by omega⟩ (v : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b h => by
      have := hSideVerts_head_last v ⟨0, by omega⟩ (v : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b ha hb h1 h2 => by
      have ha_b := hpts_b a ha; have hb_b := hpts_b b hb
      have ha_c := hpts_c a ha; have hb_c := hpts_c b hb
      obtain ⟨hcost, hedges⟩ := hSideVerts_spec (L := L) (by omega) hsyB
        (cx₁ := a.1) (d := b.1 - a.1) (x₁ := a.2) (x₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnh, hcell⟩ := hedges e he
      refine ⟨hv, hnh, ?_⟩
      rcases hcell with hc | ⟨u', hu1, hu2, hvb⟩
      · exact Or.inl hc
      · exact Or.inr ⟨u', v - 1, Or.inl rfl, by omega, by omega, hvb⟩)
    (fun a b ha hb h1 h2 => by
      have ha_b := hpts_b a ha; have hb_b := hpts_b b hb
      have ha_c := hpts_c a ha; have hb_c := hpts_c b hb
      obtain ⟨hcost, hedges⟩ := hSideVerts_spec (L := L) hv2 hsyT
        (cx₁ := a.1) (d := b.1 - a.1) (x₁ := a.2) (x₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnh, hcell⟩ := hedges e he
      refine ⟨hv, hnh, ?_⟩
      rcases hcell with hc | ⟨u', hu1, hu2, hvb⟩
      · exact Or.inl hc
      · exact Or.inr ⟨u', v, Or.inr rfl, by omega, by omega, hvb⟩)

/-- Shared single-bridge snapping core for `snap_vBridge` and `snap_hBridge`. -/
private theorem snapBridge_core [DecidableEq GVert] {L : ℕ}
    (fL fR : (ℕ × ℝ) → GVert)
    (vertsL vertsR : (ℕ × ℝ) → (ℕ × ℝ) → List GVert)
    (Pextra : GVert × GVert → Prop)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {e₀ : GVert × GVert} {rest : List (GVert × GVert)} (hperm : H.Perm (e₀ :: rest))
    {p₁ p₂ : ℕ × ℝ}
    (he₀ : e₀ = (fL p₁, fR p₁) ∨ e₀ = (fR p₁, fL p₁))
    (hord_imp : (p₁.1 ≤ p₂.1 ∧ p₁.2 ≤ p₂.2) ∨ (p₂.1 ≤ p₁.1 ∧ p₂.2 ≤ p₁.2))
    (hz1 : gEdgeCost (fL p₁, fR p₁) = 0) (hz2 : gEdgeCost (fL p₂, fR p₂) = 0)
    (hvalid2 : IsValidGridEdge L (fL p₂, fR p₂))
    (hheadL : ∀ a b, a.1 ≤ b.1 → (vertsL a b).head? = some (fL a) ∧
      (vertsL a b).getLast? = some (fL b))
    (hheadR : ∀ a b, a.1 ≤ b.1 → (vertsR a b).head? = some (fR a) ∧
      (vertsR a b).getLast? = some (fR b))
    (hspecL : ∀ a b, (a = p₁ ∧ b = p₂ ∨ a = p₂ ∧ b = p₁) → a.1 ≤ b.1 → a.2 ≤ b.2 →
      ((vertsL a b).consecutivePairs.map gEdgeCost).sum = b.2 - a.2 ∧
      ∀ e ∈ (vertsL a b).consecutivePairs, IsValidGridEdge L e ∧ Pextra e)
    (hspecR : ∀ a b, (a = p₁ ∧ b = p₂ ∨ a = p₂ ∧ b = p₁) → a.1 ≤ b.1 → a.2 ≤ b.2 →
      ((vertsR a b).consecutivePairs.map gEdgeCost).sum = b.2 - a.2 ∧
      ∀ e ∈ (vertsR a b).consecutivePairs, IsValidGridEdge L e ∧ Pextra e) :
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge L e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum = (H.map gEdgeCost).sum + 2 * |p₂.2 - p₁.2| ∧
      ∃ extra : List (GVert × GVert),
        H' = (fL p₂, fR p₂) :: (extra ++ rest) ∧
        ∀ e ∈ extra, Pextra e := by
  classical
  have hpair : ∃ a b : ℕ × ℝ, (a = p₁ ∧ b = p₂ ∨ a = p₂ ∧ b = p₁) ∧
      a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ b.2 - a.2 = |p₂.2 - p₁.2| := by
    rcases hord_imp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p₁, p₂, Or.inl ⟨rfl, rfl⟩, h1, h2, (abs_of_nonneg (by linarith)).symm⟩
    · exact ⟨p₂, p₁, Or.inr ⟨rfl, rfl⟩, h1, h2, by rw [abs_of_nonpos (by linarith)]; ring⟩
  obtain ⟨a, b, hab_eq, h1, h2, hdiff⟩ := hpair
  let pathL := (vertsL a b).consecutivePairs
  let pathR := (vertsR a b).consecutivePairs
  let extra := pathL ++ pathR
  let H' := (fL p₂, fR p₂) :: (extra ++ rest)
  obtain ⟨hhL, hlL⟩ := hheadL a b h1
  obtain ⟨hhR, hlR⟩ := hheadR a b h1
  obtain ⟨hcostL, hedgesL⟩ := hspecL a b hab_eq h1 h2
  obtain ⟨hcostR, hedgesR⟩ := hspecR a b hab_eq h1 h2
  have hconnL : Relation.EqvGen (fun u v => (u, v) ∈ H') (fL a) (fL b) := by
    have h1' := eqvGen_consecutivePairs_mem hhL (List.mem_of_getLast? hlL)
    exact Relation.EqvGen.symm _ _ (eqvGen_mono (fun u v huv => Relation.EqvGen.rel u v (by
      simp only [H', extra, pathL, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inl huv)))) h1')
  have hconnR : Relation.EqvGen (fun u v => (u, v) ∈ H') (fR a) (fR b) := by
    have h1' := eqvGen_consecutivePairs_mem hhR (List.mem_of_getLast? hlR)
    exact Relation.EqvGen.symm _ _ (eqvGen_mono (fun u v huv => Relation.EqvGen.rel u v (by
      simp only [H', extra, pathR, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inr huv)))) h1')
  have h12L : Relation.EqvGen (fun u v => (u, v) ∈ H') (fL p₁) (fL p₂) := by
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hconnL
    · exact Relation.EqvGen.symm _ _ hconnL
  have h12R : Relation.EqvGen (fun u v => (u, v) ∈ H') (fR p₁) (fR p₂) := by
    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hconnR
    · exact Relation.EqvGen.symm _ _ hconnR
  have hLR1 : Relation.EqvGen (fun u v => (u, v) ∈ H') (fL p₁) (fR p₁) :=
    Relation.EqvGen.trans _ (fL p₂) _ h12L
      (Relation.EqvGen.trans _ (fR p₂) _
        (Relation.EqvGen.rel _ _ List.mem_cons_self)
        (Relation.EqvGen.symm _ _ h12R))
  have hH_to_H' : ∀ u v, Relation.EqvGen (fun x y => (x, y) ∈ H) u v →
      Relation.EqvGen (fun x y => (x, y) ∈ H') u v := by
    intro u v huv
    refine eqvGen_mono (fun x y hxy => ?_) huv
    rcases List.mem_cons.mp (hperm.mem_iff.mp hxy) with heq | hrest
    · rcases he₀ with h | h
      · rw [← heq] at h
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]; exact hLR1
      · rw [← heq] at h
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]; exact Relation.EqvGen.symm _ _ hLR1
    · exact Relation.EqvGen.rel x y (List.mem_cons_of_mem _ (List.mem_append_right _ hrest))
  have hfL1_root : Relation.EqvGen (fun x y => (x, y) ∈ H') (fL p₁) root := by
    have hc := hH_to_H' _ _ (hconn e₀ (hperm.mem_iff.mpr List.mem_cons_self))
    rcases he₀ with h | h
    · rw [h] at hc; exact hc
    · rw [h] at hc; exact Relation.EqvGen.trans _ (fR p₁) _ hLR1 hc
  refine ⟨H', ?_, ?_, ?_, ?_, ?_, extra, rfl, ?_⟩
  · -- Even degrees
    intro x
    have hH_deg : degree H x =
        (if x = fL p₁ then 1 else 0) + (if x = fR p₁ then 1 else 0) + degree rest x := by
      rw [degree_perm hperm x, degree_cons]
      rcases he₀ with h | h
      · rw [h]; simp only [ends]
      · rw [h]; simp only [ends]; omega
    have hH_ev := heven x
    have hL_ev := degree_consecutivePairs_parity hhL hlL x
    have hR_ev := degree_consecutivePairs_parity hhR hlR x
    have hdeg' : degree H' x =
        (if x = fL p₂ then 1 else 0) + (if x = fR p₂ then 1 else 0) +
        degree (vertsL a b).consecutivePairs x + degree (vertsR a b).consecutivePairs x +
        degree rest x := by
      simp only [H', extra, pathL, pathR, degree_cons, degree_append, ends]; omega
    rw [Nat.even_iff] at hH_ev hL_ev hR_ev ⊢
    rcases hab_eq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (rw [ha, hb] at hL_ev hR_ev hdeg'; omega)
  · -- Valid grid edges
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact hvalid2
    · rcases List.mem_append.mp he' with hex | hrest
      · rcases List.mem_append.mp hex with hL | hR
        · exact (hedgesL e hL).1
        · exact (hedgesR e hR).1
      · exact hvalid e (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hrest))
  · -- Connectivity preservation
    intro x hx; exact hH_to_H' x root hx
  · -- All edges connected to `root`
    intro e he
    rcases List.mem_cons.mp he with rfl | he'
    · exact Relation.EqvGen.trans _ (fL p₁) _ (Relation.EqvGen.symm _ _ h12L) hfL1_root
    · rcases List.mem_append.mp he' with hex | hrest
      · rcases List.mem_append.mp hex with hL | hR
        · have hmem_v : e.1 ∈ vertsL a b := (consecutivePairs_mem_endpoints hL).1
          have hc1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
            simp only [H', extra, pathL, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl (Or.inl huv)))) (eqvGen_consecutivePairs_mem hhL hmem_v)
          rcases hab_eq with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [ha] at hc1; exact Relation.EqvGen.trans _ (fL p₁) _ hc1 hfL1_root
          · rw [ha] at hc1; exact Relation.EqvGen.trans _ (fL p₂) _ hc1
              (Relation.EqvGen.trans _ (fL p₁) _ (Relation.EqvGen.symm _ _ h12L) hfL1_root)
        · have hmem_v : e.1 ∈ vertsR a b := (consecutivePairs_mem_endpoints hR).1
          have hc1 := eqvGen_mono (H₂ := H') (fun u v huv => Relation.EqvGen.rel u v (by
            simp only [H', extra, pathR, List.mem_cons, List.mem_append]
            exact Or.inr (Or.inl (Or.inr huv)))) (eqvGen_consecutivePairs_mem hhR hmem_v)
          have hfR1_root : Relation.EqvGen (fun x y => (x, y) ∈ H') (fR p₁) root :=
            Relation.EqvGen.trans _ (fL p₁) _ (Relation.EqvGen.symm _ _ hLR1) hfL1_root
          rcases hab_eq with ⟨ha, _⟩ | ⟨ha, _⟩
          · rw [ha] at hc1; exact Relation.EqvGen.trans _ (fR p₁) _ hc1 hfR1_root
          · rw [ha] at hc1; exact Relation.EqvGen.trans _ (fR p₂) _ hc1
              (Relation.EqvGen.trans _ (fR p₁) _ (Relation.EqvGen.symm _ _ h12R) hfR1_root)
      · exact hH_to_H' _ _ (hconn e (hperm.mem_iff.mpr (List.mem_cons_of_mem _ hrest)))
  · -- Exact cost equality
    have he0_zero : gEdgeCost e₀ = 0 := by
      rcases he₀ with rfl | rfl
      · exact hz1
      · simpa [Prod.swap] using (gEdgeCost_swap (fL p₁, fR p₁)).trans hz1
    have hH_cost : (H.map gEdgeCost).sum = (rest.map gEdgeCost).sum := by
      have hp := (hperm.map gEdgeCost).sum_eq
      rw [List.map_cons, List.sum_cons, he0_zero, zero_add] at hp
      exact hp
    simp only [H', extra, List.map_cons, List.sum_cons, List.map_append, List.sum_append,
      hz2, hH_cost]
    dsimp only [pathL, pathR]
    rw [hcostL, hcostR, hdiff]; ring
  · intro e he
    rcases List.mem_append.mp he with hL | hR
    · exact (hedgesL e hL).2
    · exact (hedgesR e hR).2

/-- Snaps a single vertical bridge on `x = u` from `(cy₁, y₁)` to `(cy₂, y₂)` at exact added cost
`2 * |y₂ - y₁|`, adding orthogonal `hBridge`s only at corners `x = u` strictly between `min cy₁ cy₂`
and `max cy₁ cy₂`. -/
theorem snap_vBridge {L u : ℕ} (hu1 : 1 ≤ u) [DecidableEq GVert] (hu2 : u < 2 * L)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {e₀ : GVert × GVert} {rest : List (GVert × GVert)} (hperm : H.Perm (e₀ :: rest))
    {cy₁ cy₂ : ℕ} {y₁ y₂ : ℝ}
    (he₀ : IsVBridgeAt u cy₁ y₁ e₀)
    (hb1 : cy₁ < 2 * L ∧ (cy₁ : ℝ) ≤ y₁ ∧ y₁ ≤ (cy₁ : ℝ) + 1)
    (hb2 : cy₂ < 2 * L ∧ (cy₂ : ℝ) ≤ y₂ ∧ y₂ ≤ (cy₂ : ℝ) + 1) :
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge L e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum = (H.map gEdgeCost).sum + 2 * |y₂ - y₁| ∧
      ∃ extra : List (GVert × GVert),
        H' = mkVBridge u cy₂ y₂ :: (extra ++ rest) ∧
        (∀ e ∈ extra, (∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e) ∧
          (e.1.cell = e.2.cell ∨
            ∃ cx' v', (cx' = u - 1 ∨ cx' = u) ∧
              min cy₁ cy₂ < v' ∧ v' ≤ max cy₁ cy₂ ∧
              IsHBridgeAt cx' v' (u : ℝ) e)) := by
  have hcast_u : ((u - 1 : ℕ) : ℝ) + 1 = (u : ℝ) := by rw [Nat.cast_sub hu1]; simp
  have hsxL : ((⟨1, by omega⟩ : Fin 4).1 = 1 ∧ (u : ℝ) = ((u - 1 : ℕ) : ℝ) + 1) ∨
      ((⟨1, by omega⟩ : Fin 4).1 = 3 ∧ (u : ℝ) = ((u - 1 : ℕ) : ℝ)) := Or.inl ⟨rfl, hcast_u.symm⟩
  have hsxR : ((⟨3, by omega⟩ : Fin 4).1 = 1 ∧ (u : ℝ) = (u : ℝ) + 1) ∨
      ((⟨3, by omega⟩ : Fin 4).1 = 3 ∧ (u : ℝ) = (u : ℝ)) := Or.inr ⟨rfl, rfl⟩
  have hord : (cy₁ ≤ cy₂ ∧ y₁ ≤ y₂) ∨ (cy₂ ≤ cy₁ ∧ y₂ ≤ y₁) := by
    by_cases hlt : cy₁ < cy₂
    · left; refine ⟨by omega, ?_⟩
      have : ((cy₁ : ℝ) + 1) ≤ (cy₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · by_cases hgt : cy₂ < cy₁
      · right; refine ⟨by omega, ?_⟩
        have : ((cy₂ : ℝ) + 1) ≤ (cy₁ : ℝ) := by exact_mod_cast hgt
        linarith
      · have heq : cy₁ = cy₂ := by omega
        rcases le_total y₁ y₂ with h | h
        · left; exact ⟨by omega, h⟩
        · right; exact ⟨by omega, h⟩
  exact snapBridge_core
    (fun p => GVert.port (u - 1) p.1 ⟨1, by omega⟩ p.2)
    (fun p => GVert.port u p.1 ⟨3, by omega⟩ p.2)
    (fun a b => vSideVerts (u - 1) ⟨1, by omega⟩ (u : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun a b => vSideVerts u ⟨3, by omega⟩ (u : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun e => (∀ u' cy' y', ¬ IsVBridgeAt u' cy' y' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ cx' v', (cx' = u - 1 ∨ cx' = u) ∧
          min cy₁ cy₂ < v' ∧ v' ≤ max cy₁ cy₂ ∧
          IsHBridgeAt cx' v' (u : ℝ) e))
    heven hvalid hconn hperm (p₁ := (cy₁, y₁)) (p₂ := (cy₂, y₂))
    he₀.2 hord (gEdgeCost_vBridge hu1 y₁) (gEdgeCost_vBridge hu1 y₂)
    ⟨⟨by omega, hb2.1, by simp [hb2.2.1, hb2.2.2]⟩,
     ⟨hu2, hb2.1, by simp [hb2.2.1, hb2.2.2]⟩,
     Or.inr (Or.inl ⟨u, cy₂, y₂, hu1, Or.inl rfl⟩)⟩
    (fun a b h => by
      have := vSideVerts_head_last (u - 1) ⟨1, by omega⟩ (u : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b h => by
      have := vSideVerts_head_last u ⟨3, by omega⟩ (u : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b hab h1 h2 => by
      have ha_b : a.1 < 2 * L ∧ (a.1 : ℝ) ≤ a.2 ∧ a.2 ≤ (a.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hb_b : b.1 < 2 * L ∧ (b.1 : ℝ) ≤ b.2 ∧ b.2 ≤ (b.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      obtain ⟨hcost, hedges⟩ := vSideVerts_spec (L := L) (by omega) hsxL
        (cy₁ := a.1) (d := b.1 - a.1) (y₁ := a.2) (y₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnv, hcell⟩ := hedges e he
      refine ⟨hv, hnv, ?_⟩
      rcases hcell with hc | ⟨v', hv1, hv2, hhb⟩
      · exact Or.inl hc
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inr ⟨u - 1, v', Or.inl rfl, by omega, by omega, hhb⟩)
    (fun a b hab h1 h2 => by
      have ha_b : a.1 < 2 * L ∧ (a.1 : ℝ) ≤ a.2 ∧ a.2 ≤ (a.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hb_b : b.1 < 2 * L ∧ (b.1 : ℝ) ≤ b.2 ∧ b.2 ≤ (b.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      obtain ⟨hcost, hedges⟩ := vSideVerts_spec (L := L) hu2 hsxR
        (cy₁ := a.1) (d := b.1 - a.1) (y₁ := a.2) (y₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnv, hcell⟩ := hedges e he
      refine ⟨hv, hnv, ?_⟩
      rcases hcell with hc | ⟨v', hv1, hv2, hhb⟩
      · exact Or.inl hc
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inr ⟨u, v', Or.inr rfl, by omega, by omega, hhb⟩)

/-- Snaps a single horizontal bridge on `y = v` from `(cx₁, x₁)` to `(cx₂, x₂)` at exact added cost
`2 * |x₂ - x₁|`, adding orthogonal `vBridge`s only at corners `y = v` strictly between `min cx₁ cx₂`
and `max cx₁ cx₂`. -/
theorem snap_hBridge {L v : ℕ} (hv1 : 1 ≤ v) [DecidableEq GVert] (hv2 : v < 2 * L)
    {H : List (GVert × GVert)} {root : GVert}
    (heven : ∀ x, Even (degree H x))
    (hvalid : ∀ e ∈ H, IsValidGridEdge L e)
    (hconn : ∀ e ∈ H, Relation.EqvGen (fun a b => (a, b) ∈ H) e.1 root)
    {e₀ : GVert × GVert} {rest : List (GVert × GVert)} (hperm : H.Perm (e₀ :: rest))
    {cx₁ cx₂ : ℕ} {x₁ x₂ : ℝ}
    (he₀ : IsHBridgeAt cx₁ v x₁ e₀)
    (hb1 : cx₁ < 2 * L ∧ (cx₁ : ℝ) ≤ x₁ ∧ x₁ ≤ (cx₁ : ℝ) + 1)
    (hb2 : cx₂ < 2 * L ∧ (cx₂ : ℝ) ≤ x₂ ∧ x₂ ≤ (cx₂ : ℝ) + 1) :
    ∃ H' : List (GVert × GVert),
      (∀ x, Even (degree H' x)) ∧
      (∀ e ∈ H', IsValidGridEdge L e) ∧
      (∀ x, Relation.EqvGen (fun a b => (a, b) ∈ H) x root →
        Relation.EqvGen (fun a b => (a, b) ∈ H') x root) ∧
      (∀ e ∈ H', Relation.EqvGen (fun a b => (a, b) ∈ H') e.1 root) ∧
      (H'.map gEdgeCost).sum = (H.map gEdgeCost).sum + 2 * |x₂ - x₁| ∧
      ∃ extra : List (GVert × GVert),
        H' = mkHBridge cx₂ v x₂ :: (extra ++ rest) ∧
        (∀ e ∈ extra, (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
          (e.1.cell = e.2.cell ∨
            ∃ u' cy', (cy' = v - 1 ∨ cy' = v) ∧
              min cx₁ cx₂ < u' ∧ u' ≤ max cx₁ cx₂ ∧
              IsVBridgeAt u' cy' (v : ℝ) e)) := by
  have hcast_v : ((v - 1 : ℕ) : ℝ) + 1 = (v : ℝ) := by rw [Nat.cast_sub hv1]; simp
  have hsyB : ((⟨2, by omega⟩ : Fin 4).1 = 2 ∧ (v : ℝ) = ((v - 1 : ℕ) : ℝ) + 1) ∨
      ((⟨2, by omega⟩ : Fin 4).1 = 0 ∧ (v : ℝ) = ((v - 1 : ℕ) : ℝ)) := Or.inl ⟨rfl, hcast_v.symm⟩
  have hsyT : ((⟨0, by omega⟩ : Fin 4).1 = 2 ∧ (v : ℝ) = (v : ℝ) + 1) ∨
      ((⟨0, by omega⟩ : Fin 4).1 = 0 ∧ (v : ℝ) = (v : ℝ)) := Or.inr ⟨rfl, rfl⟩
  have hord : (cx₁ ≤ cx₂ ∧ x₁ ≤ x₂) ∨ (cx₂ ≤ cx₁ ∧ x₂ ≤ x₁) := by
    by_cases hlt : cx₁ < cx₂
    · left; refine ⟨by omega, ?_⟩
      have : ((cx₁ : ℝ) + 1) ≤ (cx₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · by_cases hgt : cx₂ < cx₁
      · right; refine ⟨by omega, ?_⟩
        have : ((cx₂ : ℝ) + 1) ≤ (cx₁ : ℝ) := by exact_mod_cast hgt
        linarith
      · have heq : cx₁ = cx₂ := by omega
        rcases le_total x₁ x₂ with h | h
        · left; exact ⟨by omega, h⟩
        · right; exact ⟨by omega, h⟩
  exact snapBridge_core
    (fun p => GVert.port p.1 (v - 1) ⟨2, by omega⟩ p.2)
    (fun p => GVert.port p.1 v ⟨0, by omega⟩ p.2)
    (fun a b => hSideVerts (v - 1) ⟨2, by omega⟩ (v : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun a b => hSideVerts v ⟨0, by omega⟩ (v : ℝ) a.1 a.2 (b.1 - a.1) b.2)
    (fun e => (∀ cx' v' x', ¬ IsHBridgeAt cx' v' x' e) ∧
      (e.1.cell = e.2.cell ∨
        ∃ u' cy', (cy' = v - 1 ∨ cy' = v) ∧
          min cx₁ cx₂ < u' ∧ u' ≤ max cx₁ cx₂ ∧
          IsVBridgeAt u' cy' (v : ℝ) e))
    heven hvalid hconn hperm (p₁ := (cx₁, x₁)) (p₂ := (cx₂, x₂))
    he₀.2 hord (gEdgeCost_hBridge hv1 x₁) (gEdgeCost_hBridge hv1 x₂)
    ⟨⟨hb2.1, by omega, by simp [hb2.2.1, hb2.2.2]⟩,
     ⟨hb2.1, hv2, by simp [hb2.2.1, hb2.2.2]⟩,
     Or.inr (Or.inr ⟨cx₂, v, x₂, hv1, Or.inl rfl⟩)⟩
    (fun a b h => by
      have := hSideVerts_head_last (v - 1) ⟨2, by omega⟩ (v : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b h => by
      have := hSideVerts_head_last v ⟨0, by omega⟩ (v : ℝ) a.1 (b.1 - a.1) a.2 b.2
      rwa [Nat.add_sub_cancel' h] at this)
    (fun a b hab h1 h2 => by
      have ha_b : a.1 < 2 * L ∧ (a.1 : ℝ) ≤ a.2 ∧ a.2 ≤ (a.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hb_b : b.1 < 2 * L ∧ (b.1 : ℝ) ≤ b.2 ∧ b.2 ≤ (b.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      obtain ⟨hcost, hedges⟩ := hSideVerts_spec (L := L) (by omega) hsyB
        (cx₁ := a.1) (d := b.1 - a.1) (x₁ := a.2) (x₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnh, hcell⟩ := hedges e he
      refine ⟨hv, hnh, ?_⟩
      rcases hcell with hc | ⟨u', hu1, hu2, hvb⟩
      · exact Or.inl hc
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inr ⟨u', v - 1, Or.inl rfl, by omega, by omega, hvb⟩)
    (fun a b hab h1 h2 => by
      have ha_b : a.1 < 2 * L ∧ (a.1 : ℝ) ≤ a.2 ∧ a.2 ≤ (a.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      have hb_b : b.1 < 2 * L ∧ (b.1 : ℝ) ≤ b.2 ∧ b.2 ≤ (b.1 : ℝ) + 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
      obtain ⟨hcost, hedges⟩ := hSideVerts_spec (L := L) hv2 hsyT
        (cx₁ := a.1) (d := b.1 - a.1) (x₁ := a.2) (x₂ := b.2)
        (by omega) ha_b.2.1 ha_b.2.2 (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.1)
        (by rw [Nat.add_sub_cancel' h1]; exact hb_b.2.2) h2
      refine ⟨hcost, fun e he => ?_⟩
      obtain ⟨hv, hnh, hcell⟩ := hedges e he
      refine ⟨hv, hnh, ?_⟩
      rcases hcell with hc | ⟨u', hu1, hu2, hvb⟩
      · exact Or.inl hc
      · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact Or.inr ⟨u', v, Or.inr rfl, by omega, by omega, hvb⟩)

end Papers.arxiv_2209_05520
