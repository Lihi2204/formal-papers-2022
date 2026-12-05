module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Mömke, Hang Zhou, "Capacitated
   Vehicle Routing in Graphic Metrics", arXiv:2210.09806, https://arxiv.org/abs/2210.09806.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09806.Structure
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Tour Partitioning (ITP) and Theorem 2 (`thm:CVRP`)

This module formalizes the Iterated Tour Partitioning (ITP) algorithm of Haimovich and
Rinnooy Kan (1985) and Altinkemer and Gavish (1990), together with Section 4 of Mömke and Zhou,
*Capacitated Vehicle Routing in Graphic Metrics* (`arXiv:2210.09806`):

* `itpSolution` and `itpCost`: the iterated tour partitioning algorithm applied to a TSP tour
  $S$, taking the best among the $k$ modular offset partitions of the terminals in visit order,
* `itp_upper_bound`: Lemma `lem:ITP-upper-bound` (`main.tex:447-450`), proved completely from
  first principles under standard Lean axioms,
* `itp_approx_of_tsp_bound`: Theorem `thm:CVRP` (`main.tex:157-162, 451-463`),
* `betterTour`: returns the shorter of two TSP tours, together with its convex-combination cost
  bound used in Corollary `cor:all`.

## Main definitions

* `Papers.arxiv_2210_09806.itpSolution`: feasible CVRP solution computed by the ITP algorithm.
* `Papers.arxiv_2210_09806.itpCost`: cost $\mathrm{ITP}(S)$ of the ITP solution.
* `Papers.arxiv_2210_09806.betterTour`: the shorter of two TSP tours.

## Main results

* `Papers.arxiv_2210_09806.itp_upper_bound`:
  $\mathrm{ITP}(S) \le \mathrm{rad} + \left(1 - \frac{1}{k}\right)\mathrm{cost}(S)$.
* `Papers.arxiv_2210_09806.itp_approx_of_tsp_bound`:
  if $\mathrm{cost}(S) \le \beta n + \gamma \mathrm{opt}_{\mathrm{TSP}}$ with
  $\beta \ge \frac{1}{2}$ and $\gamma \ge 0$, then
  $\mathrm{ITP}(S) \le \left(\beta + \gamma + \frac{1}{2}\right)\mathrm{opt}$.
-/

public section

namespace Papers.arxiv_2210_09806

open SimpleGraph

variable {W : Type*}

/-! ### Walk prefix, suffix, and slicing helpers -/

/-- Drop the first `a` steps of a walk `p`, starting at `p.getVert a`. -/
private def walkDrop {G : SimpleGraph W} :
    {u w : W} → (p : G.Walk u w) → (a : ℕ) → G.Walk (p.getVert a) w
  | _, _, Walk.nil, 0 => Walk.nil
  | _, _, Walk.nil, _ + 1 => Walk.nil
  | _, _, Walk.cons hadj rest, 0 => Walk.cons hadj rest
  | _, _, Walk.cons _ rest, a + 1 => walkDrop rest a

private theorem length_walkDrop {G : SimpleGraph W} {u w : W} (p : G.Walk u w) (a : ℕ) :
    (walkDrop p a).length = p.length - a := by
  induction p generalizing a with
  | nil => cases a <;> simp [walkDrop]
  | cons hadj rest ih =>
    cases a with
    | zero => exact rfl
    | succ a =>
      have h : (walkDrop (Walk.cons hadj rest) (a + 1)).length = (walkDrop rest a).length := rfl
      rw [h, ih a, Walk.length_cons]
      omega

private theorem getVert_walkDrop {G : SimpleGraph W} {u w : W} (p : G.Walk u w) (a i : ℕ) :
    (walkDrop p a).getVert i = p.getVert (a + i) := by
  induction p generalizing a with
  | nil => cases a <;> simp [walkDrop]
  | cons hadj rest ih =>
    cases a with
    | zero => rw [Nat.zero_add]; rfl
    | succ a =>
      have h : (walkDrop (Walk.cons hadj rest) (a + 1)).getVert i = (walkDrop rest a).getVert i :=
        rfl
      rw [h, ih a, Nat.succ_add, Walk.getVert_cons_succ]

/-- Take the first `d` steps of a walk `p`, ending at `p.getVert d`. -/
private def walkTake {G : SimpleGraph W} :
    {u w : W} → (p : G.Walk u w) → (d : ℕ) → G.Walk u (p.getVert d)
  | _, _, Walk.nil, 0 => Walk.nil
  | _, _, Walk.nil, _ + 1 => Walk.nil
  | _, _, Walk.cons _ _, 0 => Walk.nil
  | _, _, Walk.cons hadj rest, d + 1 => Walk.cons hadj (walkTake rest d)

private theorem length_walkTake {G : SimpleGraph W} {u w : W} (p : G.Walk u w) (d : ℕ) :
    (walkTake p d).length = min d p.length := by
  induction p generalizing d with
  | nil => cases d <;> simp [walkTake]
  | cons hadj rest ih =>
    cases d with
    | zero => exact rfl
    | succ d =>
      have h : (walkTake (Walk.cons hadj rest) (d + 1)).length = (walkTake rest d).length + 1 := rfl
      rw [h, ih d, Walk.length_cons]
      omega

private theorem getVert_walkTake {G : SimpleGraph W} {u w : W} (p : G.Walk u w) {d i : ℕ}
    (hi : i ≤ d) : (walkTake p d).getVert i = p.getVert i := by
  induction p generalizing d i with
  | nil => cases d <;> simp [walkTake]
  | cons hadj rest ih =>
    cases d with
    | zero =>
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      exact rfl
    | succ d =>
      cases i with
      | zero => simp [walkTake]
      | succ i =>
        have h : (walkTake (Walk.cons hadj rest) (d + 1)).getVert (i + 1) =
            (walkTake rest d).getVert i := rfl
        rw [h, ih (Nat.le_of_succ_le_succ hi), Walk.getVert_cons_succ]

/-- Subwalk of `p` from position `a` to position `b` (`a ≤ b ≤ p.length`). -/
private def walkSlice {G : SimpleGraph W} {u w : W} (p : G.Walk u w) {a b : ℕ} (hab : a ≤ b) :
    G.Walk (p.getVert a) (p.getVert b) :=
  (walkTake (walkDrop p a) (b - a)).copy rfl (by
    rw [getVert_walkDrop, Nat.add_sub_cancel' hab])

private theorem length_walkSlice {G : SimpleGraph W} {u w : W} (p : G.Walk u w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (walkSlice p hab).length = b - a := by
  simp only [walkSlice, Walk.length_copy, length_walkTake, length_walkDrop]
  omega

private theorem getVert_mem_support_walkSlice {G : SimpleGraph W} {u w : W} (p : G.Walk u w)
    {a b i : ℕ} (hab : a ≤ b) (hai : a ≤ i) (hib : i ≤ b) :
    p.getVert i ∈ (walkSlice p hab).support := by
  have hmem : (walkTake (walkDrop p a) (b - a)).getVert (i - a) ∈
      (walkTake (walkDrop p a) (b - a)).support := Walk.getVert_mem_support _ _
  have hv : (walkTake (walkDrop p a) (b - a)).getVert (i - a) = p.getVert i := by
    rw [getVert_walkTake _ (by omega), getVert_walkDrop, Nat.add_sub_cancel' hai]
  rw [← hv]
  rw [walkSlice, Walk.support_copy]
  exact hmem

/-! ### Interval partitioning of `{0, ..., n - 1}` for modular shift `r : Fin k` -/

/-- Generate the contiguous intervals `(a, b)` partitioning `{start, ..., last}` where the first
interval ends at `min firstEnd last` and each subsequent interval has length at most `k`. -/
private def splitIntervalsAux (k last : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | fuel + 1, a, b =>
    let b' := min b last
    if b' < last then
      (a, b') :: splitIntervalsAux k last fuel (b' + 1) (b' + k)
    else
      [(a, b')]

/-- The partition of `{0, ..., n - 1}` (for `n ≥ 1`) with shift `r : Fin k`:
the first interval is `[0, min r (n - 1)]`, and subsequent intervals have size at most `k`
with internal split points `j ∈ {0, ..., n - 2}` satisfying `j % k = r.val`. -/
private def splitIntervals (n k r : ℕ) : List (ℕ × ℕ) :=
  splitIntervalsAux k (n - 1) n 0 r

/-- Every interval `(a, b)` produced by `splitIntervalsAux` satisfies `a ≤ b ≤ last`,
and for `b = a + step` with `step < k` and `fuel ≥ last + 1 - a`, the intervals partition
`[a, last]` with each interval having length `b - a + 1 ≤ k`. -/
private theorem splitIntervalsAux_spec (k last : ℕ) (hk : 1 ≤ k) :
    ∀ (fuel a b : ℕ), a ≤ last → a ≤ b → b - a < k → last + 1 - a ≤ fuel →
      let L := splitIntervalsAux k last fuel a b
      (∀ p ∈ L, p.1 ≤ p.2 ∧ p.2 ≤ last ∧ p.2 - p.1 + 1 ≤ k) ∧
      (L.Pairwise fun p₁ p₂ => p₁.2 < p₂.1) ∧
      (∀ i, a ≤ i → i ≤ last → ∃ p ∈ L, p.1 ≤ i ∧ i ≤ p.2) := by
  intro fuel
  induction fuel with
  | zero => intro a b hal _ _ hfuel; omega
  | succ fuel ih =>
    intro a b hal hab hstep hfuel
    dsimp [splitIntervalsAux]
    set b' := min b last
    have hab' : a ≤ b' := le_min hab hal
    have hb'l : b' ≤ last := min_le_right b last
    have hlen : b' - a + 1 ≤ k := by omega
    by_cases hlt : b' < last
    · rw [ite_eq_left hlt]
      have hrec := ih (b' + 1) (b' + k) hlt (by omega) (by omega) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨hab', hb'l, hlen⟩
        · exact hrec.1 p hrest
      · rw [List.pairwise_cons]
        refine ⟨?_, hrec.2.1⟩
        intro p hp
        -- Every p in the recursive call has p.1 ≥ b' + 1.
        have hstart : ∀ (f a' b' : ℕ), a' ≤ last → a' ≤ b' → last + 1 - a' ≤ f →
            ∀ q ∈ splitIntervalsAux k last f a' b', a' ≤ q.1 := by
          intro f
          induction f with
          | zero => intro a' _ h1 _ h3; omega
          | succ f ihf =>
            intro a' b'' h1 h2 h3 q hq
            dsimp [splitIntervalsAux] at hq
            by_cases hlt' : min b'' last < last
            · rw [ite_eq_left hlt'] at hq
              rcases List.mem_cons.mp hq with rfl | hqrest
              · exact le_rfl
              · have := ihf (min b'' last + 1) (min b'' last + k) hlt' (by omega) (by omega)
                  q hqrest
                omega
            · rw [ite_eq_right hlt'] at hq
              simp only [List.mem_singleton] at hq
              rw [hq]
        have := hstart fuel (b' + 1) (b' + k) hlt (by omega) (by omega) p hp
        omega
      · intro i hai hil
        by_cases hib' : i ≤ b'
        · exact ⟨(a, b'), List.mem_cons_self .., hai, hib'⟩
        · obtain ⟨p, hp, hp1, hp2⟩ := hrec.2.2 i (by omega) hil
          exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩
    · rw [ite_eq_right hlt]
      have hb'eq : b' = last := by omega
      refine ⟨?_, by simp, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        rw [hp]
        exact ⟨hab', hb'l, hlen⟩
      · intro i hai hil
        exact ⟨(a, b'), List.mem_singleton_self _, hai, hb'eq ▸ hil⟩

/-- Exact cost identity for the intervals produced by `splitIntervalsAux`:
given endpoint costs `d : ℕ → ℕ` and monotone positions `pos : ℕ → ℕ`, the sum of
`d p.1 + (pos p.2 - pos p.1) + d p.2` over all intervals `p` in `splitIntervalsAux` equals
`d a + d last` plus the split-endpoint costs at all `j ∈ [a, last - 1]` with `j % k = r`,
plus the segment lengths `pos (j + 1) - pos j` at all `j ∈ [a, last - 1]` with `j % k ≠ r`. -/
private theorem splitIntervalsAux_cost_eq (k last r : ℕ) (hk : 1 ≤ k) (_hr : r < k)
    (d pos : ℕ → ℕ) (hpos : ∀ i j, i ≤ j → j ≤ last → pos i ≤ pos j) :
    ∀ (fuel a b : ℕ), a ≤ last → a ≤ b → b - a < k → b % k = r → last + 1 - a ≤ fuel →
      ((splitIntervalsAux k last fuel a b).map fun p =>
          d p.1 + (pos p.2 - pos p.1) + d p.2).sum =
        d a + d last +
          (∑ j ∈ Finset.Ico a last, if j % k = r then d j + d (j + 1) else 0) +
          (∑ j ∈ Finset.Ico a last, if j % k ≠ r then pos (j + 1) - pos j else 0) := by
  intro fuel
  induction fuel with
  | zero => intro a b hal _ _ _ hfuel; omega
  | succ fuel ih =>
    intro a b hal hab hstep hmod hfuel
    dsimp [splitIntervalsAux]
    set b' := min b last
    have hab' : a ≤ b' := le_min hab hal
    have hb'l : b' ≤ last := min_le_right b last
    -- Helper: for any j ∈ [a, b'), j % k ≠ r (since b - a < k and b % k = r).
    have hnomod : ∀ j, a ≤ j → j < b' → j % k ≠ r := by
      intro j haj hjb'
      have hjb : j < b := lt_of_lt_of_le hjb' (min_le_left b last)
      intro hjm
      have hbd := Nat.div_add_mod b k
      have hjd := Nat.div_add_mod j k
      have hlt_q : j / k < b / k := by nlinarith
      have hge_diff : k * (b / k - j / k) ≤ b - j := by
        have h1 : k * (j / k) + k * (b / k - j / k) = k * (b / k) := by
          rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hlt_q)]
        omega
      have hge_k : k ≤ k * (b / k - j / k) := Nat.le_mul_of_pos_right k (by omega)
      omega
    -- Telescoping sum of pos (j + 1) - pos j over [a, b').
    have hteles : ∀ x y, x ≤ y → y ≤ last →
        ∑ j ∈ Finset.Ico x y, (pos (j + 1) - pos j) = pos y - pos x := by
      intro x y hxy hyl
      induction y with
      | zero =>
        have hx0 : x = 0 := Nat.le_zero.mp hxy
        subst hx0
        simp
      | succ y ihy =>
        rcases Nat.eq_or_lt_of_le hxy with rfl | hlt
        · simp
        · have hxy' : x ≤ y := Nat.le_of_lt_succ hlt
          rw [Finset.sum_Ico_succ_top hxy', ihy hxy' (Nat.le_of_succ_le hyl)]
          have h1 := hpos x y hxy' (Nat.le_of_succ_le hyl)
          have h2 := hpos y (y + 1) (Nat.le_succ y) hyl
          omega
    by_cases hlt : b' < last
    · rw [ite_eq_left hlt]
      have hb'eq : b' = b := by omega
      have hmod' : (b' + k) % k = r := by rw [Nat.add_mod_right, hb'eq, hmod]
      have hrec := ih (b' + 1) (b' + k) hlt (by omega) (by omega) hmod' (by omega)
      simp only [List.map_cons, List.sum_cons, hrec]
      -- Split both Finset.Ico a last sums at b' and b' + 1.
      have hsplit1 :
          ∑ j ∈ Finset.Ico a last, (if j % k = r then d j + d (j + 1) else 0) =
            (d b' + d (b' + 1)) +
              ∑ j ∈ Finset.Ico (b' + 1) last, (if j % k = r then d j + d (j + 1) else 0) := by
        rw [← Finset.sum_Ico_consecutive (f := fun j => if j % k = r then d j + d (j + 1) else 0)
          hab' (Nat.le_of_lt hlt)]
        have hzero :
            ∑ j ∈ Finset.Ico a b', (if j % k = r then d j + d (j + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          exact ite_eq_right (hnomod j hj.1 hj.2)
        rw [hzero, zero_add, Finset.sum_eq_sum_Ico_succ_bot hlt,
          ite_eq_left (hb'eq ▸ hmod)]
      have hsplit2 :
          ∑ j ∈ Finset.Ico a last, (if j % k ≠ r then pos (j + 1) - pos j else 0) =
            (pos b' - pos a) +
              ∑ j ∈ Finset.Ico (b' + 1) last,
                (if j % k ≠ r then pos (j + 1) - pos j else 0) := by
        rw [← Finset.sum_Ico_consecutive
          (f := fun j => if j % k ≠ r then pos (j + 1) - pos j else 0)
          hab' (Nat.le_of_lt hlt)]
        have hfirst :
            ∑ j ∈ Finset.Ico a b', (if j % k ≠ r then pos (j + 1) - pos j else 0) =
              pos b' - pos a := by
          calc
            ∑ j ∈ Finset.Ico a b', (if j % k ≠ r then pos (j + 1) - pos j else 0)
                = ∑ j ∈ Finset.Ico a b', (pos (j + 1) - pos j) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [Finset.mem_Ico] at hj
                    exact ite_eq_left (hnomod j hj.1 hj.2)
            _ = pos b' - pos a := hteles a b' hab' hb'l
        rw [hfirst, Finset.sum_eq_sum_Ico_succ_bot hlt,
          ite_eq_right (not_not.mpr (hb'eq ▸ hmod)), zero_add]
      rw [hsplit1, hsplit2]
      omega
    · rw [ite_eq_right hlt]
      have hb'eq : b' = last := by omega
      simp only [List.map_singleton, List.sum_singleton, hb'eq]
      have hzero :
          ∑ j ∈ Finset.Ico a last, (if j % k = r then d j + d (j + 1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        rw [Finset.mem_Ico] at hj
        exact ite_eq_right (hnomod j hj.1 (hb'eq.symm ▸ hj.2))
      have hall :
          ∑ j ∈ Finset.Ico a last, (if j % k ≠ r then pos (j + 1) - pos j else 0) =
            pos last - pos a := by
        calc
          ∑ j ∈ Finset.Ico a last, (if j % k ≠ r then pos (j + 1) - pos j else 0)
              = ∑ j ∈ Finset.Ico a last, (pos (j + 1) - pos j) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Finset.mem_Ico] at hj
                  exact ite_eq_left (hnomod j hj.1 (hb'eq.symm ▸ hj.2))
          _ = pos last - pos a := hteles a last hal le_rfl
      rw [hzero, hall]
      omega

/-! ### The Iterated Tour Partitioning (ITP) algorithm -/

/-- First occurrence position of a terminal `v` along a TSP tour `S`. -/
private noncomputable def firstPos {G : SimpleGraph W} {O : W} {S : G.Walk O O}
    (hS : IsTSPTour G O S) (v : W) : ℕ := by
  classical
  exact Nat.find (Walk.mem_support_iff_exists_getVert.mp (isTSPTour_iff.mp hS v))

private theorem firstPos_spec {G : SimpleGraph W} {O : W} {S : G.Walk O O}
    (hS : IsTSPTour G O S) (v : W) :
    S.getVert (firstPos hS v) = v ∧ firstPos hS v ≤ S.length := by
  classical
  exact Nat.find_spec (Walk.mem_support_iff_exists_getVert.mp (isTSPTour_iff.mp hS v))

/-- For a nonempty terminal set, the strictly increasing visit positions of all terminals along
a TSP tour `S`. -/
private noncomputable def terminalPositions [Fintype W] {G : SimpleGraph W} {O : W}
    {S : G.Walk O O} (hS : IsTSPTour G O S) : Fin (terminals O).card ↪o ℕ := by
  classical
  let posSet : Finset ℕ := (terminals O).image (firstPos hS)
  have hinj : Set.InjOn (firstPos hS) (terminals O : Set W) := by
    intro u _ v _ heq
    have hu := (firstPos_spec hS u).1
    have hv := (firstPos_spec hS v).1
    rw [← hu, heq, hv]
  have hcard : posSet.card = (terminals O).card := Finset.card_image_of_injOn hinj
  exact posSet.orderEmbOfFin hcard

private theorem terminalPositions_le_length [Fintype W] {G : SimpleGraph W} {O : W}
    {S : G.Walk O O} (hS : IsTSPTour G O S) (i : Fin (terminals O).card) :
    terminalPositions hS i ≤ S.length := by
  classical
  have hmem : terminalPositions hS i ∈ (terminals O).image (firstPos hS) :=
    Finset.orderEmbOfFin_mem _ _ i
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hmem
  rw [← hv]
  exact (firstPos_spec hS v).2

private theorem getVert_terminalPositions_mem [Fintype W] {G : SimpleGraph W} {O : W}
    {S : G.Walk O O} (hS : IsTSPTour G O S) (i : Fin (terminals O).card) :
    S.getVert (terminalPositions hS i) ∈ terminals O := by
  classical
  have hmem : terminalPositions hS i ∈ (terminals O).image (firstPos hS) :=
    Finset.orderEmbOfFin_mem _ _ i
  obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp hmem
  rw [← hveq, (firstPos_spec hS v).1]
  exact hv

private theorem getVert_terminalPositions_bijective [Fintype W] {G : SimpleGraph W} {O : W}
    {S : G.Walk O O} (hS : IsTSPTour G O S) :
    ∀ v ∈ terminals O, ∃! i : Fin (terminals O).card,
      S.getVert (terminalPositions hS i) = v := by
  classical
  intro v hv
  have hmem : firstPos hS v ∈ (terminals O).image (firstPos hS) :=
    Finset.mem_image_of_mem _ hv
  have hrange :
      Set.range (terminalPositions hS) = ((terminals O).image (firstPos hS) : Set ℕ) :=
    Finset.range_orderEmbOfFin _ _
  have hmem_range : firstPos hS v ∈ Set.range (terminalPositions hS) := by
    rw [hrange]
    exact Finset.mem_coe.mpr hmem
  obtain ⟨i, hi⟩ := hmem_range
  refine ⟨i, ?_, ?_⟩
  · dsimp only
    rw [hi, (firstPos_spec hS v).1]
  · intro j hj
    have hjmem : terminalPositions hS j ∈ (terminals O).image (firstPos hS) :=
      Finset.orderEmbOfFin_mem _ _ j
    obtain ⟨u, _, hueq⟩ := Finset.mem_image.mp hjmem
    have huv : u = v := by
      have hu := (firstPos_spec hS u).1
      rw [← hu, hueq, hj]
    subst huv
    exact (terminalPositions hS).injective (hueq.symm.trans hi.symm)

/-- The CVRP feasible solution produced by the shifted ITP partition for modular offset
`r : Fin k` (when `1 ≤ (terminals O).card`). -/
private noncomputable def itpShiftSolution [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S)
    (hn : 1 ≤ (terminals O).card) (r : Fin k) : FeasibleSolution G O k := by
  classical
  let n := (terminals O).card
  let emb := terminalPositions hS
  let vOf : ℕ → W := fun i =>
    if h : i < n then S.getVert (emb ⟨i, h⟩) else O
  let posOf : ℕ → ℕ := fun i =>
    if h : i < n then emb ⟨i, h⟩ else S.length
  let mkTour : ℕ × ℕ → ServedTour G O := fun p =>
    if h : p.1 ≤ p.2 ∧ p.2 < n then
      let pa := emb ⟨p.1, Nat.lt_of_le_of_lt h.1 h.2⟩
      let pb := emb ⟨p.2, h.2⟩
      have hpab : pa ≤ pb := emb.monotone h.1
      let wStart : G.Walk O (S.getVert pa) :=
        Classical.choose (hconn.exists_walk_length_eq_dist O (S.getVert pa))
      let wMid : G.Walk (S.getVert pa) (S.getVert pb) := walkSlice S hpab
      let wEnd : G.Walk (S.getVert pb) O :=
        Classical.choose (hconn.exists_walk_length_eq_dist (S.getVert pb) O)
      { walk := (wStart.append wMid).append wEnd
        served := (Finset.Icc p.1 p.2).image vOf
        served_ne_depot := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          rw [Finset.mem_Icc] at hi
          have hin : i < n := Nat.lt_of_le_of_lt hi.2 h.2
          simp only [vOf, dite_eq_left hin]
          exact mem_terminals.mp (getVert_terminalPositions_mem hS ⟨i, hin⟩)
        served_subset_support := by
          intro v hv
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          rw [Finset.mem_Icc] at hi
          have hin : i < n := Nat.lt_of_le_of_lt hi.2 h.2
          simp only [vOf, dite_eq_left hin]
          rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
          left; right
          exact getVert_mem_support_walkSlice S hpab
            (emb.monotone (show (⟨p.1, _⟩ : Fin n) ≤ ⟨i, hin⟩ from hi.1))
            (emb.monotone (show (⟨i, hin⟩ : Fin n) ≤ ⟨p.2, h.2⟩ from hi.2)) }
    else
      ⟨Walk.nil, ∅, by simp, by simp⟩
  have hspec := splitIntervalsAux_spec k (n - 1) hk n 0 r.val (by omega) (Nat.zero_le _) r.isLt
    (by omega)
  refine
    { tours := (splitIntervals n k r.val).map mkTour
      card_served_le := by
        intro t ht
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
        obtain ⟨h1, h2, h3⟩ := hspec.1 p hp
        have hcond : p.1 ≤ p.2 ∧ p.2 < n := ⟨h1, by omega⟩
        simp only [mkTour, dite_eq_left hcond]
        refine (Finset.card_image_le).trans ?_
        rw [Nat.card_Icc]
        omega
      pairwise_disjoint := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hspec.2.1
        intro p₁ p₂ hp₁ hp₂ hlt
        obtain ⟨h1a, h1b, _⟩ := hspec.1 p₁ hp₁
        obtain ⟨h2a, h2b, _⟩ := hspec.1 p₂ hp₂
        have hc1 : p₁.1 ≤ p₁.2 ∧ p₁.2 < n := ⟨h1a, by omega⟩
        have hc2 : p₂.1 ≤ p₂.2 ∧ p₂.2 < n := ⟨h2a, by omega⟩
        simp only [mkTour, dite_eq_left hc1, dite_eq_left hc2]
        rw [Finset.disjoint_left]
        intro v hv₁ hv₂
        obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp hv₁
        obtain ⟨i₂, hi₂, heq⟩ := Finset.mem_image.mp hv₂
        rw [Finset.mem_Icc] at hi₁ hi₂
        have hi₁n : i₁ < n := Nat.lt_of_le_of_lt hi₁.2 hc1.2
        have hi₂n : i₂ < n := Nat.lt_of_le_of_lt hi₂.2 hc2.2
        simp only [vOf, dite_eq_left hi₁n, dite_eq_left hi₂n] at heq
        have hvmem := getVert_terminalPositions_mem hS ⟨i₁, hi₁n⟩
        have huniq := (getVert_terminalPositions_bijective hS _ hvmem).unique
          (show S.getVert (terminalPositions hS ⟨i₁, hi₁n⟩) =
            S.getVert (terminalPositions hS ⟨i₁, hi₁n⟩) from rfl) heq
        have : i₁ = i₂ := congrArg Fin.val huniq
        omega
      covers_all := by
        intro v hv
        obtain ⟨i, hi, _⟩ := getVert_terminalPositions_bijective hS v (mem_terminals.mpr hv)
        obtain ⟨p, hp, hp1, hp2⟩ := hspec.2.2 i.val (Nat.zero_le _) (by omega)
        obtain ⟨h1, h2, _⟩ := hspec.1 p hp
        have hc : p.1 ≤ p.2 ∧ p.2 < n := ⟨h1, by omega⟩
        refine ⟨mkTour p, List.mem_map_of_mem hp, ?_⟩
        simp only [mkTour, dite_eq_left hc]
        refine Finset.mem_image.mpr ⟨i.val, Finset.mem_Icc.mpr ⟨hp1, hp2⟩, ?_⟩
        have hin : i.val < n := i.isLt
        simp only [vOf, dite_eq_left hin]
        exact hi }

/-- Exact cost of `itpShiftSolution r`. -/
private theorem cost_itpShiftSolution [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S)
    (hn : 1 ≤ (terminals O).card) (r : Fin k) :
    let n := (terminals O).card
    let emb := terminalPositions hS
    let d : ℕ → ℕ := fun i => if h : i < n then G.dist (S.getVert (emb ⟨i, h⟩)) O else 0
    let pos : ℕ → ℕ := fun i => if h : i < n then emb ⟨i, h⟩ else S.length
    (itpShiftSolution hconn O hk hS hn r).cost =
      d 0 + d (n - 1) +
        (∑ j ∈ Finset.Ico 0 (n - 1), if j % k = r.val then d j + d (j + 1) else 0) +
        (∑ j ∈ Finset.Ico 0 (n - 1), if j % k ≠ r.val then pos (j + 1) - pos j else 0) := by
  classical
  intro n emb d pos
  have hspec := splitIntervalsAux_spec k (n - 1) hk n 0 r.val (by omega) (Nat.zero_le _) r.isLt
    (by omega)
  have hpos_mono : ∀ i j, i ≤ j → j ≤ n - 1 → pos i ≤ pos j := by
    intro i j hij hj
    have hin : i < n := by omega
    have hjn : j < n := by omega
    simp only [pos, dite_eq_left hin, dite_eq_left hjn]
    exact emb.monotone (show (⟨i, hin⟩ : Fin n) ≤ ⟨j, hjn⟩ from hij)
  have hcost_list :
      (itpShiftSolution hconn O hk hS hn r).cost =
        ((splitIntervals n k r.val).map fun p => d p.1 + (pos p.2 - pos p.1) + d p.2).sum := by
    rw [FeasibleSolution.cost_eq]
    change (((splitIntervals n k r.val).map _).map ServedTour.cost).sum = _
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨h1, h2, _⟩ := hspec.1 p hp
    have hc : p.1 ≤ p.2 ∧ p.2 < n := ⟨h1, by omega⟩
    have hp1n : p.1 < n := Nat.lt_of_le_of_lt h1 hc.2
    simp only [Function.comp_def, ServedTour.cost_eq]
    rw [dite_eq_left hc]
    simp only [Walk.length_append]
    rw [Classical.choose_spec (hconn.exists_walk_length_eq_dist O _),
      Classical.choose_spec (hconn.exists_walk_length_eq_dist _ O),
      length_walkSlice S _ (terminalPositions_le_length hS ⟨p.2, hc.2⟩),
      SimpleGraph.dist_comm]
    simp only [d, pos, dite_eq_left hp1n, dite_eq_left hc.2]
    rfl
  rw [hcost_list]
  exact splitIntervalsAux_cost_eq k (n - 1) r.val hk r.isLt d pos hpos_mono
    n 0 r.val (by omega) (Nat.zero_le _) r.isLt (Nat.mod_eq_of_lt r.isLt) (by omega)

/-- The **Iterated Tour Partitioning (ITP)** algorithm applied to a TSP tour `S`
(Haimovich and Rinnooy Kan 1985; Altinkemer and Gavish 1990; `main.tex:248-250, 443-450`):
evaluates all $k$ modular offset partitions `itpShiftSolution r` and returns a minimum-cost one. -/
noncomputable def itpSolution [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S) :
    FeasibleSolution G O k := by
  classical
  exact if hn : 1 ≤ (terminals O).card then
    itpShiftSolution hconn O hk hS hn
      (Classical.choose (Finset.exists_min_image Finset.univ
        (fun r : Fin k => (itpShiftSolution hconn O hk hS hn r).cost)
        ⟨⟨0, hk⟩, Finset.mem_univ _⟩))
  else
    { tours := []
      card_served_le := by simp
      pairwise_disjoint := by simp
      covers_all := by
        intro v hv
        have hpos : 0 < (terminals O).card := Finset.card_pos.mpr ⟨v, mem_terminals.mpr hv⟩
        omega }

/-- The cost $\mathrm{ITP}(S)$ of the solution computed by the iterated tour partitioning
algorithm applied on a TSP tour $S$ (`main.tex:444`). -/
noncomputable def itpCost [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S) : ℕ :=
  (itpSolution hconn O hk hS).cost

theorem opt_le_itpCost [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S) :
    opt G O k ≤ itpCost hconn O hk hS :=
  opt_le_cost (itpSolution hconn O hk hS)

/-- **Lemma (`lem:ITP-upper-bound`, Altinkemer and Gavish 1990; `main.tex:447-450`)**:
for any TSP tour $S$ on $V \cup \{O\}$ and capacity $k \ge 1$,
$$\mathrm{ITP}(S) \le \mathrm{rad} + \left(1 - \frac{1}{k}\right)\cdot \mathrm{cost}(S).$$ -/
theorem itp_upper_bound [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S) :
    (itpCost hconn O hk hS : ℝ) ≤
      radiusCost G O k + (1 - 1 / (k : ℝ)) * (S.length : ℝ) := by
  classical
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hn : 1 ≤ (terminals O).card
  · set n := (terminals O).card
    set emb := terminalPositions hS
    let d : ℕ → ℕ := fun i => if h : i < n then G.dist (S.getVert (emb ⟨i, h⟩)) O else 0
    let pos : ℕ → ℕ := fun i => if h : i < n then emb ⟨i, h⟩ else S.length
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hmin : ∀ r : Fin k,
        itpCost hconn O hk hS ≤ (itpShiftSolution hconn O hk hS hn r).cost := by
      intro r
      have hsol_eq :
          itpSolution hconn O hk hS =
            itpShiftSolution hconn O hk hS hn
              (Classical.choose (Finset.exists_min_image Finset.univ
                (fun r' : Fin k => (itpShiftSolution hconn O hk hS hn r').cost) hne)) := by
        unfold itpSolution
        exact dite_eq_left hn
      rw [show itpCost hconn O hk hS = (itpSolution hconn O hk hS).cost from rfl, hsol_eq]
      exact (Classical.choose_spec (Finset.exists_min_image Finset.univ
        (fun r' : Fin k => (itpShiftSolution hconn O hk hS hn r').cost) hne)).2 r
        (Finset.mem_univ r)
    -- Sum the costs over all k shifts r : Fin k.
    have hsum_le :
        k * itpCost hconn O hk hS ≤
          ∑ r : Fin k, (itpShiftSolution hconn O hk hS hn r).cost := by
      calc
        k * itpCost hconn O hk hS = ∑ _r : Fin k, itpCost hconn O hk hS := by simp
        _ ≤ ∑ r : Fin k, (itpShiftSolution hconn O hk hS hn r).cost :=
              Finset.sum_le_sum fun r _ => hmin r
    -- Evaluate ∑ r, cost(itpShiftSolution r).
    have hsum_shifts :
        ∑ r : Fin k, (itpShiftSolution hconn O hk hS hn r).cost =
          k * (d 0 + d (n - 1)) +
            (∑ j ∈ Finset.Ico 0 (n - 1), (d j + d (j + 1))) +
            (k - 1) * (∑ j ∈ Finset.Ico 0 (n - 1), (pos (j + 1) - pos j)) := by
      have hrew : ∀ r : Fin k,
          (itpShiftSolution hconn O hk hS hn r).cost =
            (d 0 + d (n - 1)) +
              (∑ j ∈ Finset.Ico 0 (n - 1), if j % k = r.val then d j + d (j + 1) else 0) +
              (∑ j ∈ Finset.Ico 0 (n - 1), if j % k ≠ r.val then pos (j + 1) - pos j else 0) :=
        fun r => cost_itpShiftSolution hconn O hk hS hn r
      simp_rw [hrew]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ _r : Fin k, (d 0 + d (n - 1)) = k * (d 0 + d (n - 1)) := by simp
      have h2 :
          ∑ r : Fin k, (∑ j ∈ Finset.Ico 0 (n - 1),
              if j % k = r.val then d j + d (j + 1) else 0) =
            ∑ j ∈ Finset.Ico 0 (n - 1), (d j + d (j + 1)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : j % k < k := Nat.mod_lt j hk
        rw [Finset.sum_eq_single ⟨j % k, hlt⟩]
        · simp
        · intro r _ hne'
          exact ite_eq_right fun heq => hne' (Fin.ext heq.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      have h3 :
          ∑ r : Fin k, (∑ j ∈ Finset.Ico 0 (n - 1),
              if j % k ≠ r.val then pos (j + 1) - pos j else 0) =
            (k - 1) * ∑ j ∈ Finset.Ico 0 (n - 1), (pos (j + 1) - pos j) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : j % k < k := Nat.mod_lt j hk
        have hcard_ne :
            (Finset.univ.filter fun r : Fin k => j % k ≠ r.val).card = k - 1 := by
          have heq_f :
              Finset.univ.filter (fun r : Fin k => j % k ≠ r.val) =
                Finset.univ.erase ⟨j % k, hlt⟩ := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
              and_true]
            exact ⟨fun h heq => h (congrArg Fin.val heq).symm,
              fun h heq => h (Fin.ext heq.symm)⟩
          rw [heq_f, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
        calc
          ∑ r : Fin k, (if j % k ≠ r.val then pos (j + 1) - pos j else 0)
              = ∑ _r ∈ Finset.univ.filter (fun r : Fin k => j % k ≠ r.val),
                  (pos (j + 1) - pos j) := by rw [Finset.sum_filter]
          _ = (k - 1) * (pos (j + 1) - pos j) := by
                rw [Finset.sum_const, hcard_ne, smul_eq_mul]
      rw [h1, h2, h3]
    -- Identify ∑ j ∈ [0, n-1), (d j + d (j+1)) + d 0 + d (n-1) = 2 * ∑_{v ∈ V} dist(v, O).
    have hsum_d_pair :
        (∑ j ∈ Finset.Ico 0 (n - 1), (d j + d (j + 1))) + d 0 + d (n - 1) =
          2 * ∑ i ∈ Finset.range n, d i := by
      have h1 : ∀ m : ℕ, 1 ≤ m →
          (∑ j ∈ Finset.Ico 0 (m - 1), (d j + d (j + 1))) + d 0 + d (m - 1) =
            2 * ∑ i ∈ Finset.range m, d i := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp; ring
          | succ m =>
            have hstep : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
            have hm1 : 1 ≤ m + 1 := by omega
            rw [hstep, Finset.sum_Ico_succ_top (Nat.zero_le _), Finset.sum_range_succ]
            have hprev := ih hm1
            have : m + 1 - 1 = m := by omega
            rw [this] at hprev ⊢
            omega
      exact h1 n hn
    -- Identify ∑_{i < n} d i = ∑_{v ∈ terminals O} G.dist v O.
    have hsum_d_eq : ∑ i ∈ Finset.range n, d i = ∑ v ∈ terminals O, G.dist v O := by
      rw [← Fin.sum_univ_eq_sum_range d n]
      refine Finset.sum_nbij (fun i : Fin n => S.getVert (emb i)) ?_ ?_ ?_ ?_
      · intro i _
        exact getVert_terminalPositions_mem hS i
      · intro i₁ _ i₂ _ heq
        have hvmem := getVert_terminalPositions_mem hS i₁
        exact (getVert_terminalPositions_bijective hS _ hvmem).unique rfl heq.symm
      · intro v hv
        obtain ⟨i, hi, _⟩ := getVert_terminalPositions_bijective hS v hv
        exact ⟨i, Finset.mem_univ i, hi⟩
      · intro i _
        have hin : i.val < n := i.isLt
        simp only [d, dite_eq_left hin]
        rfl
    -- Telescope ∑_{j < n-1} (pos (j+1) - pos j) = pos (n-1) - pos 0.
    have hteles_pos :
        ∑ j ∈ Finset.Ico 0 (n - 1), (pos (j + 1) - pos j) = pos (n - 1) - pos 0 := by
      have hmono : ∀ a b, a ≤ b → b ≤ n - 1 → pos a ≤ pos b := by
        intro a b hab hb
        have han : a < n := by omega
        have hbn : b < n := by omega
        simp only [pos, dite_eq_left han, dite_eq_left hbn]
        exact emb.monotone (show (⟨a, han⟩ : Fin n) ≤ ⟨b, hbn⟩ from hab)
      have hgen : ∀ y, y ≤ n - 1 → ∑ j ∈ Finset.Ico 0 y, (pos (j + 1) - pos j) = pos y - pos 0 := by
        intro y hy
        induction y with
        | zero => simp
        | succ y ihy =>
          rw [Finset.sum_Ico_succ_top (Nat.zero_le _), ihy (Nat.le_of_succ_le hy)]
          have h1 := hmono 0 y (Nat.zero_le _) (Nat.le_of_succ_le hy)
          have h2 := hmono y (y + 1) (Nat.le_succ y) hy
          omega
      exact hgen (n - 1) le_rfl
    -- Bound d 0 ≤ pos 0 and d (n - 1) ≤ S.length - pos (n - 1).
    have hn0 : 0 < n := by omega
    have hn1 : n - 1 < n := by omega
    have hd0_le : d 0 ≤ pos 0 := by
      simp only [d, pos, dite_eq_left hn0]
      have hwalk : G.dist O (S.getVert (emb ⟨0, hn0⟩)) ≤ (walkTake S (emb ⟨0, hn0⟩)).length :=
        G.dist_le (walkTake S (emb ⟨0, hn0⟩))
      rw [SimpleGraph.dist_comm] at hwalk
      exact hwalk.trans (by rw [length_walkTake]; exact min_le_left _ _)
    have hdn_le : d (n - 1) ≤ S.length - pos (n - 1) := by
      simp only [d, pos, dite_eq_left hn1]
      have hwalk := G.dist_le (walkDrop S (emb ⟨n - 1, hn1⟩))
      rwa [length_walkDrop] at hwalk
    have hpos_bounds : pos 0 ≤ pos (n - 1) ∧ pos (n - 1) ≤ S.length := by
      simp only [pos, dite_eq_left hn0, dite_eq_left hn1]
      exact ⟨emb.monotone (show (⟨0, hn0⟩ : Fin n) ≤ ⟨n - 1, hn1⟩ from Nat.zero_le _),
        terminalPositions_le_length hS ⟨n - 1, hn1⟩⟩
    -- Combine into the integer inequality k * ITP(S) ≤ 2 * ∑ dist + (k - 1) * S.length.
    have hnat_bound :
        k * itpCost hconn O hk hS ≤
          2 * (∑ v ∈ terminals O, G.dist v O) + (k - 1) * S.length := by
      have hsum_ineq := hsum_le
      rw [hsum_shifts, hteles_pos] at hsum_ineq
      have hlen_bound : d 0 + d (n - 1) + (pos (n - 1) - pos 0) ≤ S.length := by omega
      have hkmul : (k - 1) * (d 0 + d (n - 1) + (pos (n - 1) - pos 0)) ≤ (k - 1) * S.length :=
        Nat.mul_le_mul_left (k - 1) hlen_bound
      have hk_split : k * (d 0 + d (n - 1)) = (k - 1) * (d 0 + d (n - 1)) + (d 0 + d (n - 1)) := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.add_mul]
      rw [← hsum_d_eq, ← hsum_d_pair]
      rw [hk_split] at hsum_ineq
      rw [Nat.mul_add] at hkmul
      omega
    -- Divide by k > 0 in ℝ.
    have hreal :
        (k : ℝ) * (itpCost hconn O hk hS : ℝ) ≤
          2 * (∑ v ∈ terminals O, (G.dist v O : ℝ)) + ((k : ℝ) - 1) * (S.length : ℝ) := by
      have hcast :
          ((k * itpCost hconn O hk hS : ℕ) : ℝ) ≤
            ((2 * (∑ v ∈ terminals O, G.dist v O) + (k - 1) * S.length : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat_bound
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
        Nat.cast_sub hk] at hcast
      push_cast at hcast
      exact hcast
    rw [radiusCost_eq]
    have hmul_rhs :
        (k : ℝ) * ((2 / (k : ℝ)) * (∑ v ∈ terminals O, (G.dist v O : ℝ)) +
          (1 - 1 / (k : ℝ)) * (S.length : ℝ)) =
          2 * (∑ v ∈ terminals O, (G.dist v O : ℝ)) + ((k : ℝ) - 1) * (S.length : ℝ) := by
      field_simp
    have hle_mul :
        (k : ℝ) * (itpCost hconn O hk hS : ℝ) ≤
          (k : ℝ) * ((2 / (k : ℝ)) * (∑ v ∈ terminals O, (G.dist v O : ℝ)) +
            (1 - 1 / (k : ℝ)) * (S.length : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hle_mul hk_pos
  · -- Degenerate n = 0 case: itpCost = 0 ≤ rhs.
    have hzero : itpCost hconn O hk hS = 0 := by
      have hsol_nil : (itpSolution hconn O hk hS).tours = [] := by
        unfold itpSolution
        rw [dite_eq_right hn]
      rw [show itpCost hconn O hk hS = (itpSolution hconn O hk hS).cost from rfl,
        FeasibleSolution.cost_eq, hsol_nil]
      simp
    rw [hzero, Nat.cast_zero]
    have hrad : 0 ≤ radiusCost G O k := radiusCost_nonneg G O k
    have h1 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      rw [sub_nonneg, div_le_one hk_pos]
      exact hk1
    have hS_nn : (0 : ℝ) ≤ (S.length : ℝ) := Nat.cast_nonneg _
    nlinarith

/-! ### Theorem 2 (`thm:CVRP`) and convex tour selection -/

/-- **Theorem 2 (`thm:CVRP`, `main.tex:157-162, 439-463`)**:
let $S$ be a traveling salesman tour on $V \cup \{O\}$ of cost at most
$\beta \cdot n + \gamma \cdot \mathrm{opt}_{\mathrm{TSP}}$ with $\beta \ge \frac{1}{2}$ and
$\gamma \ge 0$. Then the iterated tour partitioning algorithm applied on $S$ yields a
$(\beta + \gamma + \frac{1}{2})$-approximate solution to the graphic CVRP. -/
theorem itp_approx_of_tsp_bound [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W)
    {k : ℕ} (hk : 1 ≤ k) {S : G.Walk O O} (hS : IsTSPTour G O S)
    {β γ : ℝ} (hβ : 1 / 2 ≤ β) (hγ : 0 ≤ γ)
    (hbound : (S.length : ℝ) ≤ β * ((terminals O).card : ℝ) + γ * (optTSP G O : ℝ)) :
    (itpCost hconn O hk hS : ℝ) ≤ (β + γ + 1 / 2) * (opt G O k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h1k_nonneg : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one hk_pos]; exact hk1
  have h1k_le_one : 1 - 1 / (k : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have hitp := itp_upper_bound hconn O hk hS
  have hstruct := structure_theorem hconn O hk
  have hn_le_opt : ((terminals O).card : ℝ) ≤ (opt G O k : ℝ) :=
    Nat.cast_le.mpr (card_terminals_le_opt hconn O hk)
  have htsp_le_opt : (optTSP G O : ℝ) ≤ (opt G O k : ℝ) :=
    Nat.cast_le.mpr (optTSP_le_opt hconn O hk)
  have hn_nonneg : (0 : ℝ) ≤ ((terminals O).card : ℝ) := Nat.cast_nonneg _
  have htsp_nonneg : (0 : ℝ) ≤ (optTSP G O : ℝ) := Nat.cast_nonneg _
  have hstep1 :
      (itpCost hconn O hk hS : ℝ) ≤
        radiusCost G O k +
          (1 - 1 / (k : ℝ)) * (β * ((terminals O).card : ℝ) + γ * (optTSP G O : ℝ)) := by
    nlinarith
  have halg :
      radiusCost G O k +
          (1 - 1 / (k : ℝ)) * (β * ((terminals O).card : ℝ) + γ * (optTSP G O : ℝ)) =
        (radiusCost G O k + ((terminals O).card : ℝ) / 2 -
          ((terminals O).card : ℝ) / (2 * (k : ℝ) ^ 2)) +
        (β - 1 / 2 + 1 / (2 * (k : ℝ) ^ 2) - β / (k : ℝ)) * ((terminals O).card : ℝ) +
        (1 - 1 / (k : ℝ)) * γ * (optTSP G O : ℝ) := by
    field_simp
    ring
  have hcoeff_le : 1 / (2 * (k : ℝ) ^ 2) - β / (k : ℝ) ≤ 0 := by
    have h1 : 1 / (2 * (k : ℝ) ^ 2) ≤ 1 / (2 * (k : ℝ)) := by
      have hden : 2 * (k : ℝ) ≤ 2 * (k : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) hden
    have h2 : 1 / (2 * (k : ℝ)) ≤ β / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith
    linarith
  have hterm_n :
      (β - 1 / 2 + 1 / (2 * (k : ℝ) ^ 2) - β / (k : ℝ)) * ((terminals O).card : ℝ) ≤
        (β - 1 / 2) * (opt G O k : ℝ) := by
    have h1 : (β - 1 / 2 + 1 / (2 * (k : ℝ) ^ 2) - β / (k : ℝ)) * ((terminals O).card : ℝ) ≤
        (β - 1 / 2) * ((terminals O).card : ℝ) := by nlinarith
    have h2 : (β - 1 / 2) * ((terminals O).card : ℝ) ≤ (β - 1 / 2) * (opt G O k : ℝ) := by
      nlinarith
    linarith
  have hterm_tsp :
      (1 - 1 / (k : ℝ)) * γ * (optTSP G O : ℝ) ≤ γ * (opt G O k : ℝ) := by
    have h1 : (1 - 1 / (k : ℝ)) * γ * (optTSP G O : ℝ) ≤ γ * (optTSP G O : ℝ) := by
      nlinarith [mul_nonneg hγ htsp_nonneg]
    have h2 : γ * (optTSP G O : ℝ) ≤ γ * (opt G O k : ℝ) := by nlinarith
    linarith
  linarith

/-- Return the shorter of two TSP tours (`main.tex:188, 190, 516, 531`). -/
def betterTour {G : SimpleGraph W} {O : W} (S₁ S₂ : G.Walk O O) : G.Walk O O :=
  if S₁.length ≤ S₂.length then S₁ else S₂

theorem isTSPTour_betterTour {G : SimpleGraph W} {O : W} {S₁ S₂ : G.Walk O O}
    (h₁ : IsTSPTour G O S₁) (h₂ : IsTSPTour G O S₂) :
    IsTSPTour G O (betterTour S₁ S₂) := by
  dsimp [betterTour]
  split_ifs
  · exact h₁
  · exact h₂

theorem length_betterTour_le_left {G : SimpleGraph W} {O : W} (S₁ S₂ : G.Walk O O) :
    (betterTour S₁ S₂).length ≤ S₁.length := by
  dsimp [betterTour]
  split_ifs with h
  · exact le_rfl
  · omega

theorem length_betterTour_le_right {G : SimpleGraph W} {O : W} (S₁ S₂ : G.Walk O O) :
    (betterTour S₁ S₂).length ≤ S₂.length := by
  dsimp [betterTour]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Convex combination bound for `betterTour`: for any `w ∈ [0, 1]`,
`cost(betterTour S₁ S₂) ≤ w * cost(S₁) + (1 - w) * cost(S₂)`. -/
theorem length_betterTour_le_convex {G : SimpleGraph W} {O : W} (S₁ S₂ : G.Walk O O)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ((betterTour S₁ S₂).length : ℝ) ≤ w * (S₁.length : ℝ) + (1 - w) * (S₂.length : ℝ) := by
  have h1 : ((betterTour S₁ S₂).length : ℝ) ≤ (S₁.length : ℝ) :=
    Nat.cast_le.mpr (length_betterTour_le_left S₁ S₂)
  have h2 : ((betterTour S₁ S₂).length : ℝ) ≤ (S₂.length : ℝ) :=
    Nat.cast_le.mpr (length_betterTour_le_right S₁ S₂)
  nlinarith

end Papers.arxiv_2210_09806
