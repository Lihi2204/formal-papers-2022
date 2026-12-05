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

public import Papers.arxiv_2209_05520.QuadtreeDPPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Integer-Scaled Leaf-Cell Routing for the Arora–Asano DP

Implements integer-scaled leaf-cell routing matching `leafPairsRealCost`:
- `leafDetourNatCost`, `leafBestDetourIdx`, `leafPairsNatCost`, `leafDetourWalks`
- Real-cost soundness (`leafPairsNatCost_sound`) and completeness (`leafPairsNatCost_complete`)
- Polynomial-time computability (`computableInPolyTime_leafPairsNatCost`,
  `computableInPolyTime_leafDetourWalks`)
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Exact Integer-Scaled Leaf-Cell Routing (`leafPairsNatCost`, `leafDetourWalks`) -/

/-- Integer-scaled cost of routing `pairs` across leaf cell `b` when segment index `i` detours
through the leaf center `gridCenterScaled m0 b.1`. -/
@[expose] def leafDetourNatCost (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ))
    (i : ℕ) : ℕ :=
  let c := gridCenterScaled m0 b.1
  (pairs.zipIdx.map fun pq =>
    let u := portalPt m0 b pq.1.1
    let v := portalPt m0 b pq.1.2
    if pq.2 = i then natDistUpper prec u c + natDistUpper prec c v
    else natDistUpper prec u v).sum

/-- Optimal segment index `< pairs.length` for detouring through leaf center `b.1`. -/
@[expose] def leafBestDetourIdx (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ)) : ℕ :=
  argminBy (leafDetourNatCost prec m0 b pairs) (fun a b => decide (a < b)) 0
    (List.range pairs.length)

/-- Integer-scaled leaf-cell cost matching `leafPairsRealCost m0 b pairs vis`. -/
@[expose] def leafPairsNatCost (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ))
    (vis : Bool) : ℕ :=
  if !vis then
    (pairs.map fun p => natDistUpper prec (portalPt m0 b p.1) (portalPt m0 b p.2)).sum
  else
    leafDetourNatCost prec m0 b pairs (leafBestDetourIdx prec m0 b pairs)

/-- Concrete leaf-cell segment walks placing `visList` on the optimal detour segment when
`vis = true`, and empty walks on all other segments. -/
@[expose] def leafDetourWalks (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ)) (vis : Bool)
    (visList : List (Option ℕ)) : List (List (Option ℕ)) :=
  if !vis then List.replicate pairs.length []
  else
    let bi := leafBestDetourIdx prec m0 b pairs
    (List.range pairs.length).map fun i => if i = bi then visList else []

theorem leafDetourWalks_eq (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ)) (vis : Bool)
    (visList : List (Option ℕ)) :
    leafDetourWalks prec m0 b pairs vis visList =
      if !vis then List.replicate pairs.length []
      else
        let bi := leafBestDetourIdx prec m0 b pairs
        (List.range pairs.length).map fun i => if i = bi then visList else [] := rfl

theorem leafBestDetourIdx_lt {prec m0 : ℕ} {b : DBox} {pairs : List (ℕ × ℕ)}
    (hne : 0 < pairs.length) :
    leafBestDetourIdx prec m0 b pairs < pairs.length := by
  unfold leafBestDetourIdx
  rcases argminBy_mem (leafDetourNatCost prec m0 b pairs) (fun a b => decide (a < b)) 0
    (List.range pairs.length) with h | h
  · rw [h]; exact hne
  · exact List.mem_range.mp h

theorem leafDetourWalks_length (prec m0 : ℕ) (b : DBox) (pairs : List (ℕ × ℕ)) (vis : Bool)
    (visList : List (Option ℕ)) :
    (leafDetourWalks prec m0 b pairs vis visList).length = pairs.length := by
  unfold leafDetourWalks; split_ifs <;> simp

theorem leafDetourWalks_flatten_perm {prec m0 : ℕ} {b : DBox} {pairs : List (ℕ × ℕ)}
    {vis : Bool} {visList : List (Option ℕ)}
    (hvis : vis = false → visList = []) (hne : vis = true → 0 < pairs.length) :
    (leafDetourWalks prec m0 b pairs vis visList).flatten.Perm visList := by
  unfold leafDetourWalks
  cases vis with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, hvis rfl, List.flatten_replicate_nil]
    exact List.Perm.refl _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set bi := leafBestDetourIdx prec m0 b pairs
    have hbi : bi < pairs.length := leafBestDetourIdx_lt (hne rfl)
    have hfl : ∀ (n : ℕ), bi < n →
        (((List.range n).map fun i => if i = bi then visList else []).flatten) = visList := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hlt
        rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
          List.flatten_singleton]
        by_cases hbn : bi = n
        · subst hbn
          have hnil : ((List.range bi).map fun i => if i = bi then visList else []).flatten =
              [] := by
            rw [List.flatten_eq_nil_iff]
            intro l hl
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
            have hi' : i < bi := List.mem_range.mp hi
            simp [Nat.ne_of_lt hi']
          simp [hnil]
        · rw [ih (by omega)]; simp [Ne.symm hbn]
    rw [hfl pairs.length hbi]

private theorem walkCostPoints_const_eq {u c v : Plane} {l : List Plane}
    (hl : ∀ p ∈ l, p = c) (hne : l ≠ []) :
    walkCostPoints u l v = dist u c + dist c v := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have hx : x = c := hl x List.mem_cons_self
    rw [hx, walkCostPoints_cons]
    have hrest :
        ∀ (m : List Plane), (∀ p ∈ m, p = c) → walkCostPoints c m v = dist c v := by
      intro m; induction m with
      | nil => intro _; simp [walkCostPoints_nil]
      | cons y ys ih =>
        intro hm
        have hy : y = c := hm y List.mem_cons_self
        rw [hy, walkCostPoints_cons, dist_self, zero_add]
        exact ih fun p hp => hm p (List.mem_cons_of_mem _ hp)
    rw [hrest xs (fun p hp => hl p (List.mem_cons_of_mem _ hp))]

/-- Soundness of `leafPairsNatCost`: the real scaled Euclidean cost of `leafDetourWalks` is at
most `(leafPairsNatCost prec m0 b pairs vis : ℝ) / (prec : ℝ)`. -/
theorem leafPairsNatCost_sound {prec m0 : ℕ} (hprec : 0 < prec) {b : DBox}
    {pairs : List (ℕ × ℕ)} {vis : Bool} {visList : List (Option ℕ)}
    {nodePos : Option ℕ → Plane}
    (hloc : ∀ o ∈ visList, nodePos o = natPtToPlane (gridCenterScaled m0 b.1)) :
    ((pairs.zip (leafDetourWalks prec m0 b pairs vis visList)).map fun e =>
      walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
        (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))).sum ≤
      (leafPairsNatCost prec m0 b pairs vis : ℝ) / (prec : ℝ) := by
  have hp_pos : (0 : ℝ) < (prec : ℝ) := by exact_mod_cast hprec
  rw [le_div_iff₀ hp_pos, mul_comm, list_sum_mul_left_real, List.map_map]
  unfold leafPairsNatCost leafDetourWalks
  cases vis with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hzip : (pairs.zip (List.replicate pairs.length ([] : List (Option ℕ)))).map
        ((fun x => (prec : ℝ) * x) ∘ fun e =>
          walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
            (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))) =
        pairs.map fun p => (prec : ℝ) *
          dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2)) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.length_map, List.length_zip, List.length_replicate, min_self] at h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_replicate, Function.comp_apply,
        List.map_nil, walkCostPoints_nil]
    rw [hzip, Nat.cast_list_sum, List.map_map]
    refine List.sum_le_sum fun p _ => ?_
    exact (natDistUpper_bounds prec (portalPt m0 b p.1) (portalPt m0 b p.2)).1
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set bi := leafBestDetourIdx prec m0 b pairs
    unfold leafDetourNatCost
    rw [Nat.cast_list_sum, List.map_map]
    have hzip : (pairs.zip ((List.range pairs.length).map fun i =>
        if i = bi then visList else [])).map
        ((fun x => (prec : ℝ) * x) ∘ fun e =>
          walkCostPoints (natPtToPlane (portalPt m0 b e.1.1))
            (e.2.map nodePos) (natPtToPlane (portalPt m0 b e.1.2))) =
        pairs.zipIdx.map fun pq => (prec : ℝ) *
          walkCostPoints (natPtToPlane (portalPt m0 b pq.1.1))
            ((if pq.2 = bi then visList else []).map nodePos)
            (natPtToPlane (portalPt m0 b pq.1.2)) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.length_map, List.length_zip, List.length_range, min_self] at h1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_zipIdx,
        Nat.zero_add, Function.comp_apply]
    rw [hzip]
    refine List.sum_le_sum fun pq _ => ?_
    simp only [Function.comp_apply]
    by_cases hbi : pq.2 = bi
    · simp only [hbi, ↓reduceIte, Nat.cast_add]
      have h1 := (natDistUpper_bounds prec (portalPt m0 b pq.1.1) (gridCenterScaled m0 b.1)).1
      have h2 := (natDistUpper_bounds prec (gridCenterScaled m0 b.1) (portalPt m0 b pq.1.2)).1
      cases hvisL : visList with
      | nil =>
        simp only [List.map_nil, walkCostPoints_nil]
        have htri := dist_triangle (natPtToPlane (portalPt m0 b pq.1.1))
          (natPtToPlane (gridCenterScaled m0 b.1)) (natPtToPlane (portalPt m0 b pq.1.2))
        nlinarith
      | cons o os =>
        have hconst := walkCostPoints_const_eq
          (u := natPtToPlane (portalPt m0 b pq.1.1))
          (c := natPtToPlane (gridCenterScaled m0 b.1))
          (v := natPtToPlane (portalPt m0 b pq.1.2))
          (l := (o :: os).map nodePos)
          (fun p hp => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
            exact hloc x (hvisL ▸ hx))
          (by simp)
        rw [hconst]; linarith
    · simp only [hbi, ↓reduceIte, List.map_nil, walkCostPoints_nil]
      exact (natDistUpper_bounds prec (portalPt m0 b pq.1.1) (portalPt m0 b pq.1.2)).1

private theorem foldl_min_mem_or_init {l : List ℝ} {init : ℝ} :
    l.foldl min init = init ∨ l.foldl min init ∈ l := by
  induction l generalizing init with
  | nil => left; rfl
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases ih (init := min init a) with h | h
    · rw [h]
      rcases min_choice init a with hm | hm
      · left; exact hm
      · right; rw [hm]; exact List.mem_cons_self
    · right; exact List.mem_cons_of_mem a h

/-- Completeness of `leafPairsNatCost`: the integer-scaled leaf cost exceeds
`prec * leafPairsRealCost` by at most `pairs.length + 1`. -/
theorem leafPairsNatCost_complete (prec m0 : ℕ) (b : DBox) {pairs : List (ℕ × ℕ)}
    (hne : 0 < pairs.length) (vis : Bool) :
    (leafPairsNatCost prec m0 b pairs vis : ℝ) ≤
      (prec : ℝ) * leafPairsRealCost m0 b pairs vis + ((pairs.length + 1 : ℕ) : ℝ) := by
  unfold leafPairsNatCost; rw [leafPairsRealCost_eq]
  cases vis with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [Nat.cast_list_sum, List.map_map, list_sum_mul_left_real, List.map_map]
    have hsum : (pairs.map (Nat.cast ∘ fun p =>
        natDistUpper prec (portalPt m0 b p.1) (portalPt m0 b p.2))).sum ≤
        (pairs.map fun p => (prec : ℝ) * dist (natPtToPlane (portalPt m0 b p.1))
          (natPtToPlane (portalPt m0 b p.2)) + 1).sum :=
      List.sum_le_sum fun p _ => (natDistUpper_bounds prec _ _).2
    have hadd : ∀ (l : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
        (l.map fun p => f p + 1).sum = (l.map f).sum + (l.length : ℝ) := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
          Nat.cast_one, ih]; ring
    rw [hadd] at hsum
    have hcomp : (pairs.map ((fun x => (prec : ℝ) * x) ∘ fun p =>
        dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2)))) =
        pairs.map fun p => (prec : ℝ) *
          dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2)) := rfl
    rw [hcomp]; push_cast; linarith
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set c := natPtToPlane (gridCenterScaled m0 b.1)
    set detours := pairs.map fun p =>
      dist (natPtToPlane (portalPt m0 b p.1)) c + dist c (natPtToPlane (portalPt m0 b p.2)) -
        dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))
    have hdet_ne : 0 < detours.length := by simpa [detours] using hne
    have hmin_mem : detours.foldl min (detours.headD 0) ∈ detours := by
      rcases foldl_min_mem_or_init (l := detours) (init := detours.headD 0) with h | h
      · rw [h]
        cases hd : detours with
        | nil => simp [hd] at hdet_ne
        | cons x xs => simp
      · exact h
    obtain ⟨i0, hi0_d, hi0_eq⟩ := List.getElem_of_mem hmin_mem
    have hi0 : i0 < pairs.length := by simpa [detours] using hi0_d
    have hle_i0 : leafDetourNatCost prec m0 b pairs (leafBestDetourIdx prec m0 b pairs) ≤
        leafDetourNatCost prec m0 b pairs i0 :=
      (argminBy_le_init_and_mem (leafDetourNatCost prec m0 b pairs) 0 (List.range pairs.length)).2
        i0 (List.mem_range.mpr hi0)
    have hle_i0R : (leafDetourNatCost prec m0 b pairs (leafBestDetourIdx prec m0 b pairs) : ℝ) ≤
        (leafDetourNatCost prec m0 b pairs i0 : ℝ) := by exact_mod_cast hle_i0
    refine hle_i0R.trans ?_
    unfold leafDetourNatCost
    rw [Nat.cast_list_sum, List.map_map]
    let f1 : (ℕ × ℕ) × ℕ → ℝ := fun pq =>
      (prec : ℝ) * dist (natPtToPlane (portalPt m0 b pq.1.1))
        (natPtToPlane (portalPt m0 b pq.1.2))
    let f2 : (ℕ × ℕ) × ℕ → ℝ := fun pq =>
      if pq.2 = i0 then
        (prec : ℝ) * (dist (natPtToPlane (portalPt m0 b pq.1.1)) c +
          dist c (natPtToPlane (portalPt m0 b pq.1.2)) -
          dist (natPtToPlane (portalPt m0 b pq.1.1)) (natPtToPlane (portalPt m0 b pq.1.2))) + 2
      else 1
    have hsum1 : (pairs.zipIdx.map (Nat.cast ∘ fun pq =>
        if pq.2 = i0 then
          natDistUpper prec (portalPt m0 b pq.1.1) (gridCenterScaled m0 b.1) +
            natDistUpper prec (gridCenterScaled m0 b.1) (portalPt m0 b pq.1.2)
        else natDistUpper prec (portalPt m0 b pq.1.1) (portalPt m0 b pq.1.2))).sum ≤
        (pairs.zipIdx.map fun pq => f1 pq + f2 pq).sum := by
      refine List.sum_le_sum fun pq _ => ?_
      simp only [Function.comp_apply, f1, f2]
      by_cases hq : pq.2 = i0
      · simp only [hq, ↓reduceIte, Nat.cast_add]
        have h1 := (natDistUpper_bounds prec (portalPt m0 b pq.1.1) (gridCenterScaled m0 b.1)).2
        have h2 := (natDistUpper_bounds prec (gridCenterScaled m0 b.1) (portalPt m0 b pq.1.2)).2
        linarith
      · simp only [hq, ↓reduceIte]
        have h1 := (natDistUpper_bounds prec (portalPt m0 b pq.1.1) (portalPt m0 b pq.1.2)).2
        linarith
    have hsum_add : (pairs.zipIdx.map fun pq => f1 pq + f2 pq).sum =
        (pairs.zipIdx.map f1).sum + (pairs.zipIdx.map f2).sum := by
      have hgen : ∀ (l : List ((ℕ × ℕ) × ℕ)),
          (l.map fun x => f1 x + f2 x).sum = (l.map f1).sum + (l.map f2).sum := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      exact hgen pairs.zipIdx
    have hfst : (pairs.zipIdx.map f1).sum =
        (prec : ℝ) * (pairs.map fun p =>
          dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))).sum := by
      rw [list_sum_mul_left_real, List.map_map]
      congr 1
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.length_map, List.length_zipIdx] at h1
      simp only [List.getElem_map, List.getElem_zipIdx, Function.comp_apply, f1]
    have hsnd : (pairs.zipIdx.map f2).sum =
        (prec : ℝ) * detours[i0]'hi0_d + ((pairs.length + 1 : ℕ) : ℝ) := by
      have hgen : ∀ (L : List (ℕ × ℕ)) (off : ℕ),
          ((L.zipIdx off).map f2).sum =
          if h : off ≤ i0 ∧ i0 < off + L.length then
            let p := L[i0 - off]'(by omega)
            (prec : ℝ) * (dist (natPtToPlane (portalPt m0 b p.1)) c +
              dist c (natPtToPlane (portalPt m0 b p.2)) -
              dist (natPtToPlane (portalPt m0 b p.1)) (natPtToPlane (portalPt m0 b p.2))) +
              (L.length : ℝ) + 1
          else (L.length : ℝ) := by
        intro L; induction L with
        | nil => intro off; simp
        | cons a as ih =>
          intro off
          simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_one, ih (off + 1), f2]
          by_cases h1 : off = i0
          · subst h1
            have hnot : ¬ (off + 1 ≤ off ∧ off < off + 1 + as.length) := by omega
            have hok : off ≤ off ∧ off < off + (as.length + 1) := by omega
            rw [dite_eq_right hnot, dite_eq_left hok]
            simp only [↓reduceIte, Nat.sub_self, List.getElem_cons_zero]
            ring
          · by_cases h2 : off + 1 ≤ i0 ∧ i0 < off + 1 + as.length
            · have hok : off ≤ i0 ∧ i0 < off + (as.length + 1) := by omega
              have hget : (a :: as)[i0 - off]'(by simp; omega) =
                  as[i0 - (off + 1)]'(by omega) := by
                have hsub : i0 - off = (i0 - (off + 1)) + 1 := by omega
                simp [hsub]
              rw [dite_eq_left h2, dite_eq_left hok]
              simp only [h1, ↓reduceIte, hget]
              ring
            · have hnot : ¬ (off ≤ i0 ∧ i0 < off + (as.length + 1)) := by omega
              rw [dite_eq_right h2, dite_eq_right hnot]
              simp only [h1, ↓reduceIte]
              ring
      have h0 := hgen pairs 0
      have hok0 : 0 ≤ i0 ∧ i0 < 0 + pairs.length := ⟨Nat.zero_le _, by simpa using hi0⟩
      rw [dite_eq_left hok0] at h0
      simp only [Nat.sub_zero] at h0
      rw [h0]
      simp only [detours, List.getElem_map]
      push_cast; ring
    rw [hsum_add, hfst, hsnd, hi0_eq] at hsum1
    linarith

theorem computableInPolyTime_leafDetourNatCost :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ =>
        leafDetourNatCost p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encNat encNat)
        (encPair encDBox (encList (encPair encNat encNat)))) encUnary)
      encNat := by
  let encPairs := encList (encPair encNat encNat)
  let encCfg := encPair (encPair encNat encNat) (encPair encDBox encPairs)
  let encIn := encPair encCfg encUnary
  have hps : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ => p.1.2.2)
      encIn encPairs := by fun_prop
  let itemFn : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) → ((ℕ × ℕ) × ℕ) → ℕ :=
    fun p e =>
      let prec := p.1.1.1; let m0 := p.1.1.2; let b := p.1.2.1
      let c := gridCenterScaled m0 b.1
      let u := portalPt m0 b e.1.1
      let v := portalPt m0 b e.1.2
      if decide (e.2 = p.2) then natDistUpper prec u c + natDistUpper prec c v
      else natDistUpper prec u v
  have hitem : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => itemFn q.1 q.2)
      (encPair encIn (encPair (encPair encNat encNat) encUnary)) encNat := by
    let encQ := encPair encIn (encPair (encPair encNat encNat) encUnary)
    have hpr : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.1.1)
        encQ encNat := by fun_prop
    have hm : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.1.2)
        encQ encNat := by fun_prop
    have hbx : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.2.1)
        encQ encDBox := by fun_prop
    have hq1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.1)
        encQ encNat := by fun_prop
    have hq2 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.1.2)
        encQ encNat := by fun_prop
    have hu := computableInPolyTime_portalPt.comp ((hm.prod hbx).prod hq1)
    have hv := computableInPolyTime_portalPt.comp ((hm.prod hbx).prod hq2)
    have hc : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) =>
          gridCenterScaled q.1.1.1.2 q.1.1.2.1.1)
        encQ (encPair encNat encNat) := by
      have hcx : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.2.1.1.1)
          encQ encNat := by fun_prop
      have hcy : ComputableInPolyTime
          (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.1.2.1.1.2)
          encQ encNat := by fun_prop
      have h2m := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hm
      have hcx' := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' h2m hcx) hm
      have hcy' := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' h2m hcy) hm
      exact computableInPolyTime_congr (hcx'.prod hcy') fun _ => by
        rw [gridCenterScaled_eq]; exact Prod.ext (by ring) (by ring)
    have hduc := computableInPolyTime_natDistUpper.comp (hpr.prod (hu.prod hc))
    have hdcv := computableInPolyTime_natDistUpper.comp (hpr.prod (hc.prod hv))
    have hduv := computableInPolyTime_natDistUpper.comp (hpr.prod (hu.prod hv))
    have hi1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.2.2)
        encQ encUnary := by fun_prop
    have hi2 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.2)
        encQ encUnary := by fun_prop
    have hcond := ComputableInPolyTime.decide_eq' hi1 hi2
    exact computableInPolyTime_congr
      (hcond.ite (ComputableInPolyTime.binary_add' hduc hdcv) hduv) fun _ => rfl
  have hmap := ComputableInPolyTime.mapWithInput (f := itemFn)
    ((ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp hps) hitem
  exact computableInPolyTime_congr (ComputableInPolyTime.binary_sum.comp hmap) fun p => by
    unfold leafDetourNatCost; simp [itemFn]

theorem computableInPolyTime_leafBestDetourIdx :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (DBox × List (ℕ × ℕ)) =>
        leafBestDetourIdx p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encNat encNat) (encPair encDBox (encList (encPair encNat encNat))))
      encUnary := by
  let encCfg :=
    encPair (encPair encNat encNat) (encPair encDBox (encList (encPair encNat encNat)))
  have hrng : ComputableInPolyTime (fun p : (ℕ × ℕ) × (DBox × List (ℕ × ℕ)) =>
      List.range p.2.2.length) encCfg (encList encUnary) := by fun_prop
  exact computableInPolyTime_congr
    (computableInPolyTime_argminBy hrng (ComputableInPolyTime.const 0)
      computableInPolyTime_leafDetourNatCost ComputableInPolyTime.binary_lt)
    fun _ => rfl

theorem computableInPolyTime_leafPairsNatCost :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool =>
        leafPairsNatCost p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair (encPair encNat encNat)
        (encPair encDBox (encList (encPair encNat encNat)))) encBool)
      encNat := by
  let encPairs := encList (encPair encNat encNat)
  let encCfg := encPair (encPair encNat encNat) (encPair encDBox encPairs)
  let encIn := encPair encCfg encBool
  have hps : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool => p.1.2.2)
      encIn encPairs := by fun_prop
  have hitem : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool) × (ℕ × ℕ) =>
        natDistUpper q.1.1.1.1 (portalPt q.1.1.1.2 q.1.1.2.1 q.2.1)
          (portalPt q.1.1.1.2 q.1.1.2.1 q.2.2))
      (encPair encIn (encPair encNat encNat)) encNat := by
    let encQ := encPair encIn (encPair encNat encNat)
    have hpr : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool) × (ℕ × ℕ) => q.1.1.1.1)
        encQ encNat := by fun_prop
    have hmb : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool) × (ℕ × ℕ) =>
          (q.1.1.1.2, q.1.1.2.1))
        encQ (encPair encNat encDBox) := by fun_prop
    have hq1 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool) × (ℕ × ℕ) => q.2.1)
        encQ encNat := by fun_prop
    have hq2 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool) × (ℕ × ℕ) => q.2.2)
        encQ encNat := by fun_prop
    have hu := computableInPolyTime_portalPt.comp (hmb.prod hq1)
    have hv := computableInPolyTime_portalPt.comp (hmb.prod hq2)
    exact computableInPolyTime_congr
      (computableInPolyTime_natDistUpper.comp (hpr.prod (hu.prod hv))) fun _ => rfl
  have hdir : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool =>
        (p.1.2.2.map fun q =>
          natDistUpper p.1.1.1 (portalPt p.1.1.2 p.1.2.1 q.1)
            (portalPt p.1.1.2 p.1.2.1 q.2)).sum)
      encIn encNat :=
    ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hps hitem)
  have hdet : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool =>
        leafDetourNatCost p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
          (leafBestDetourIdx p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2))
      encIn encNat :=
    computableInPolyTime_leafDetourNatCost.comp
      ((ComputableInPolyTime.fst encCfg encBool).prod
        (computableInPolyTime_leafBestDetourIdx.comp (ComputableInPolyTime.fst encCfg encBool)))
  have hnotvis : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × Bool => !p.2)
      encIn encBool := by fun_prop
  exact computableInPolyTime_congr (hnotvis.ite hdir hdet) fun _ => rfl

theorem computableInPolyTime_leafDetourWalks :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) =>
        leafDetourWalks p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair (encPair encNat encNat)
        (encPair encDBox (encList (encPair encNat encNat))))
        (encPair encBool (encList encOptionNat)))
      encWalks := by
  let encCfg := encPair (encPair encNat encNat)
    (encPair encDBox (encList (encPair encNat encNat)))
  let encR := encPair encBool (encList encOptionNat)
  let encIn := encPair encCfg encR
  have hrep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) =>
        List.replicate p.1.2.2.length ([] : List (Option ℕ)))
      encIn encWalks := by fun_prop
  have hbi : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) =>
        leafBestDetourIdx p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2)
      encIn encUnary :=
    computableInPolyTime_leafBestDetourIdx.comp (ComputableInPolyTime.fst encCfg encR)
  have hmap : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) =>
        (List.range p.1.2.2.length).map fun i =>
          if decide (i = leafBestDetourIdx p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2) then p.2.2 else [])
      encIn encWalks := by
    have hps : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) => p.1.2.2)
        encIn (encList (encPair encNat encNat)) := by fun_prop
    have hrng := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length (encPair encNat encNat)).comp hps)
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hcond : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ))) × ℕ =>
          decide (q.2 = leafBestDetourIdx q.1.1.1.1 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2))
        (encPair encIn encUnary) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encIn encUnary)
        (hbi.comp (ComputableInPolyTime.fst encIn encUnary))
    have hvis : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ))) × ℕ => q.1.2.2)
        (encPair encIn encUnary) (encList encOptionNat) := by fun_prop
    exact hcond.ite hvis (ComputableInPolyTime.const [])
  have hnotvis : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × (DBox × List (ℕ × ℕ))) × (Bool × List (Option ℕ)) =>
        !p.2.1) encIn encBool := by fun_prop
  exact computableInPolyTime_congr (hnotvis.ite hrep hmap) fun p => by
    unfold leafDetourWalks; simp

end Papers.arxiv_2209_05520
