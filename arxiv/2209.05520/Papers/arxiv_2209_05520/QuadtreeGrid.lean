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

public import Papers.arxiv_2209_05520.ScaledCost
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding-Box Integer Grid Snapping and Scaled Grid Distances (Arora–Asano Perturbation)

Implements the perturbation step of Arora (1998) and Asano–Katoh–Tamaki–Tokuyama (1997)
underlying `lem:Arora-modified` (`main.tex:633-636`) and the Euclidean TSP PTAS used in
`alg:manytours` (`main.tex:460`) and `alg:main` (`main.tex:435`):

- `ratFloorNat`: polynomial-time floor `⌊q⌋₊` for nonnegative rationals `q`.
- `ratBox`, `ratBoxSpan`: exact rational bounding box and span `B = max (xMax - xMin) (yMax - yMin)`
  with `ratBoxSpan_le_opt` (`B ≤ opt I` when `B > 0`) and `ComputableInPolyTime`.
- `snapPoint`, `snapGrid`: snaps all rational coordinates onto `{0, ..., M_eps * n}²` with
  total CVRP tour distortion at most `(8 / M_eps) * B ≤ (8 / M_eps) * opt I` for every feasible
  solution.
- `gridLogL`, `gridL`: exact power-of-two bounding side length `L = 2^h` with `N_grid + 2 ≤ L`
  and `L ≤ 2 * (N_grid + 2)`, both `ComputableInPolyTime` in unary.
- `natDistUpper`: exact integer-scaled Euclidean distance upper bound
  `prec * dist p q ≤ natDistUpper prec p q ≤ prec * dist p q + 1` on `ℕ × ℕ` with
  `ComputableInPolyTime`.
-/

public section

namespace Papers.arxiv_2209_05520

open Turing.MultiTapeTM

/-! ### Exact Floor for Nonnegative Rationals -/

/-- Natural floor `⌊q⌋₊` for nonnegative rationals `q : ℚ` (returns `0` on `q < 0`). -/
@[expose] def ratFloorNat (q : ℚ) : ℕ :=
  if q.num < 0 then 0 else q.num.natAbs / q.den

theorem ratFloorNat_bounds {q : ℚ} (hq : 0 ≤ q) :
    (ratFloorNat q : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < (ratFloorNat q : ℝ) + 1 := by
  unfold ratFloorNat
  have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hnotneg : ¬ q.num < 0 := not_lt.mpr hnn
  simp only [hnotneg, ↓reduceIte]
  have hd_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
  have hqR : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
    have h2 : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
      rw [← Int.natAbs_of_nonneg hnn]; simp
    rw [h2]
  rw [hqR, le_div_iff₀ hd_pos, div_lt_iff₀ hd_pos]
  have hdm := Nat.mod_add_div q.num.natAbs q.den
  have hlt := Nat.mod_lt q.num.natAbs q.pos
  have h1 : (q.num.natAbs / q.den : ℕ) * q.den ≤ q.num.natAbs := Nat.div_mul_le_self _ _
  have h2 : q.num.natAbs < (q.num.natAbs / q.den + 1) * q.den := by
    have : (q.num.natAbs / q.den + 1) * q.den = q.den * (q.num.natAbs / q.den) + q.den := by ring
    omega
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem ratFloorNat_natCast (k : ℕ) : ratFloorNat (k : ℚ) = k := by
  unfold ratFloorNat
  simp

theorem ratFloorNat_eq_of_div {k d : ℕ} (hd : 0 < d) :
    ratFloorNat ((k : ℚ) / (d : ℚ)) = k / d := by
  have hnn : (0 : ℚ) ≤ (k : ℚ) / (d : ℚ) := by positivity
  obtain ⟨hlo, hhi⟩ := ratFloorNat_bounds hnn
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hqR : (((k : ℚ) / (d : ℚ) : ℚ) : ℝ) = (k : ℝ) / (d : ℝ) := by push_cast; rfl
  rw [hqR, le_div_iff₀ hdR] at hlo
  rw [hqR, div_lt_iff₀ hdR] at hhi
  have hloN : ratFloorNat ((k : ℚ) / (d : ℚ)) * d ≤ k := by exact_mod_cast hlo
  have hhiN : k < (ratFloorNat ((k : ℚ) / (d : ℚ)) + 1) * d := by
    have : ((ratFloorNat ((k : ℚ) / (d : ℚ)) + 1 : ℕ) : ℝ) * (d : ℝ) =
        ((ratFloorNat ((k : ℚ) / (d : ℚ)) : ℝ) + 1) * (d : ℝ) := by push_cast; rfl
    exact_mod_cast (this.symm ▸ hhi)
  have hdm := Nat.mod_add_div k d
  have hmod := Nat.mod_lt k hd
  have hmul_le : (k / d) * d ≤ k := Nat.div_mul_le_self k d
  have hlt_mul : k < (k / d + 1) * d := by
    have : (k / d + 1) * d = d * (k / d) + d := by ring
    omega
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (ratFloorNat ((k : ℚ) / (d : ℚ)) + 1) * d ≤ (k / d) * d :=
      Nat.mul_le_mul_right d hlt
    omega
  · have : (k / d + 1) * d ≤ ratFloorNat ((k : ℚ) / (d : ℚ)) * d :=
      Nat.mul_le_mul_right d hgt
    omega

theorem computableInPolyTime_ratFloorNat :
    ComputableInPolyTime ratFloorNat encRat encNat := by
  have hneg : ComputableInPolyTime (fun q : ℚ => decide (q.num < 0)) encRat encBool :=
    ComputableInPolyTime.intBin_isNeg.comp ComputableInPolyTime.rat_num
  have hnum : ComputableInPolyTime (fun q : ℚ => q.num.natAbs) encRat encNat :=
    ComputableInPolyTime.intBin_natAbs.comp ComputableInPolyTime.rat_num
  have hdiv : ComputableInPolyTime (fun q : ℚ => q.num.natAbs / q.den) encRat encNat :=
    ComputableInPolyTime.binary_div' hnum ComputableInPolyTime.rat_den
  have h0 : ComputableInPolyTime (fun _ : ℚ => (0 : ℕ)) encRat encNat :=
    ComputableInPolyTime.const (encIn := encRat) (encOut := encNat) 0
  exact computableInPolyTime_congr (hneg.ite h0 hdiv) fun q => by
    unfold ratFloorNat; simp

/-! ### Exact Rational Bounding Box and Span Lower Bound -/

/-- Exact rational bounding box `((xMin, xMax), (yMin, yMax))` of the depot and all terminals. -/
@[expose] def ratBox (x : RatCVRPInput) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let xs := x.2.map fun p => p.1.1
  let ys := x.2.map fun p => p.1.2
  let xMin := argminBy id (fun a b => decide (a < b)) x.1.1 xs
  let xMax := argminBy id (fun a b => decide (b < a)) x.1.1 xs
  let yMin := argminBy id (fun a b => decide (a < b)) x.1.2 ys
  let yMax := argminBy id (fun a b => decide (b < a)) x.1.2 ys
  ((xMin, xMax), (yMin, yMax))

/-- Side length `B = max (xMax - xMin) (yMax - yMin)` of the bounding square of `x`. -/
@[expose] def ratBoxSpan (x : RatCVRPInput) : ℚ :=
  let b := ratBox x
  if b.1.2 - b.1.1 < b.2.2 - b.2.1 then b.2.2 - b.2.1 else b.1.2 - b.1.1

theorem ratBox_spec (x : RatCVRPInput) :
    let b := ratBox x
    (∀ p ∈ x.1 :: x.2.map Prod.fst,
      b.1.1 ≤ p.1 ∧ p.1 ≤ b.1.2 ∧ b.2.1 ≤ p.2 ∧ p.2 ≤ b.2.2) ∧
    (∃ p ∈ x.1 :: x.2.map Prod.fst, p.1 = b.1.1) ∧
    (∃ p ∈ x.1 :: x.2.map Prod.fst, p.1 = b.1.2) ∧
    (∃ p ∈ x.1 :: x.2.map Prod.fst, p.2 = b.2.1) ∧
    (∃ p ∈ x.1 :: x.2.map Prod.fst, p.2 = b.2.2) := by
  intro b
  set xs := x.2.map fun p => p.1.1
  set ys := x.2.map fun p => p.1.2
  have hxMin := argminBy_le_init_and_mem (id : ℚ → ℚ) x.1.1 xs
  have hyMin := argminBy_le_init_and_mem (id : ℚ → ℚ) x.1.2 ys
  -- Dual `argmax` property for `fun a b => decide (b < a)`
  have hargmax : ∀ (init : ℚ) (l : List ℚ),
      let r := argminBy id (fun a b => decide (b < a)) init l
      (r = init ∨ r ∈ l) ∧ init ≤ r ∧ ∀ a ∈ l, a ≤ r := by
    intro init l
    have hmem := argminBy_mem (id : ℚ → ℚ) (fun a b => decide (b < a)) init l
    refine ⟨hmem, ?_⟩
    rw [argminBy_eq]
    suffices h : ∀ (acc : ℚ) (t : List ℚ),
        let r := t.foldl (fun best a => if decide (best < a) then a else best) acc
        acc ≤ r ∧ ∀ a ∈ t, a ≤ r by
      exact h init l
    intro acc t
    induction t generalizing acc with
    | nil => exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons a as ih =>
      dsimp [List.foldl]
      split_ifs with hlt
      · have hlt' : acc < a := of_decide_eq_true hlt
        have hrec := ih a
        refine ⟨hlt'.le.trans hrec.1, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hrec.1
        · exact hrec.2 z hz'
      · have hle : a ≤ acc := not_lt.mp (of_decide_eq_false (by simpa using hlt))
        have hrec := ih acc
        refine ⟨hrec.1, ?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hle.trans hrec.1
        · exact hrec.2 z hz'
  have hxMax := hargmax x.1.1 xs
  have hyMax := hargmax x.1.2 ys
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hpm
    · exact ⟨hxMin.1, hxMax.2.1, hyMin.1, hyMax.2.1⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hpm
      exact ⟨hxMin.2 t.1.1 (List.mem_map.mpr ⟨t, ht, rfl⟩),
        hxMax.2.2 t.1.1 (List.mem_map.mpr ⟨t, ht, rfl⟩),
        hyMin.2 t.1.2 (List.mem_map.mpr ⟨t, ht, rfl⟩),
        hyMax.2.2 t.1.2 (List.mem_map.mpr ⟨t, ht, rfl⟩)⟩
  · rcases argminBy_mem (id : ℚ → ℚ) (fun a b => decide (a < b)) x.1.1 xs with h | h
    · exact ⟨x.1, List.mem_cons_self, h.symm⟩
    · obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp h
      exact ⟨t.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ht_eq⟩
  · rcases hxMax.1 with h | h
    · exact ⟨x.1, List.mem_cons_self, h.symm⟩
    · obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp h
      exact ⟨t.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ht_eq⟩
  · rcases argminBy_mem (id : ℚ → ℚ) (fun a b => decide (a < b)) x.1.2 ys with h | h
    · exact ⟨x.1, List.mem_cons_self, h.symm⟩
    · obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp h
      exact ⟨t.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ht_eq⟩
  · rcases hyMax.1 with h | h
    · exact ⟨x.1, List.mem_cons_self, h.symm⟩
    · obtain ⟨t, ht, ht_eq⟩ := List.mem_map.mp h
      exact ⟨t.1, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩), ht_eq⟩

theorem ratBoxSpan_eq_max (x : RatCVRPInput) :
    ratBoxSpan x = max ((ratBox x).1.2 - (ratBox x).1.1) ((ratBox x).2.2 - (ratBox x).2.1) := by
  unfold ratBoxSpan
  dsimp only
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

theorem ratBoxSpan_nonneg (x : RatCVRPInput) : 0 ≤ ratBoxSpan x := by
  rw [ratBoxSpan_eq_max]
  have hb := (ratBox_spec x).1 x.1 List.mem_cons_self
  exact le_max_of_le_left (by linarith)

theorem ratBoxSpan_eq_zero_imp (x : RatCVRPInput) (h0 : ratBoxSpan x = 0)
    {p : RatPoint} (hp : p ∈ x.1 :: x.2.map Prod.fst) : p = x.1 := by
  rw [ratBoxSpan_eq_max] at h0
  have hb := (ratBox_spec x).1
  have h1 := hb x.1 List.mem_cons_self
  have h2 := hb p hp
  have hx0 : (ratBox x).1.2 - (ratBox x).1.1 ≤ 0 := h0 ▸ le_max_left _ _
  have hy0 : (ratBox x).2.2 - (ratBox x).2.1 ≤ 0 := h0 ▸ le_max_right _ _
  ext <;> linarith

/-- Every feasible CVRP solution on a nonempty input `x` has cost at least the bounding-box span
`B = ratBoxSpan x`. -/
theorem ratBoxSpan_le_solCost (x : RatCVRPInput) (hx : x.ValidNonneg)
    {S : CVRPSolution} (hS : Feasible (x.toInstance hx) S) :
    (ratBoxSpan x : ℝ) ≤ solCost (x.toInstance hx) S := by
  set I := x.toInstance hx
  have hpair : ∀ p q : RatPoint, p ∈ x.1 :: x.2.map Prod.fst → q ∈ x.1 :: x.2.map Prod.fst →
      dist (ratPointToPlane p) (ratPointToPlane q) ≤ solCost I S := by
    intro p q hp hq
    have hdep_le : ∀ r ∈ x.1 :: x.2.map Prod.fst,
        2 * dist (ratPointToPlane r) I.depot ≤ solCost I S := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hrm
      · change 2 * dist (ratPointToPlane x.1) (ratPointToPlane x.1) ≤ solCost I S
        rw [dist_self, mul_zero]; exact solCost_nonneg I S
      · obtain ⟨t, ht_mem, rfl⟩ := List.mem_map.mp hrm
        obtain ⟨k, hk, hget⟩ := List.getElem_of_mem ht_mem
        have hk_flat : k ∈ S.flatten :=
          hS.covers_exact.mem_iff.mpr (List.mem_range.mpr hk)
        obtain ⟨tour, htour_mem, hk_tour⟩ := List.mem_flatten.mp hk_flat
        have hpos_k : I.posNat k = ratPointToPlane t.1 := by
          rw [I.posNat_of_lt hk]
          change ratPointToPlane (x.2[k]'hk).1 = ratPointToPlane t.1
          rw [hget]
        have h2 := two_mul_dist_le_tourCostPoints (O := I.depot)
          (pts := tour.map I.posNat) (List.mem_map_of_mem hk_tour)
        rw [hpos_k, ← tourCost_eq] at h2
        have htour_le : tourCost I tour ≤ solCost I S := by
          rw [solCost_eq]
          exact List.single_le_sum (l := S.map (tourCost I))
            (fun r hr => by
              obtain ⟨u, _, rfl⟩ := List.mem_map.mp hr
              exact tourCost_nonneg I u)
            (tourCost I tour)
            (List.mem_map.mpr ⟨tour, htour_mem, rfl⟩)
        linarith
    have htri := dist_triangle (ratPointToPlane p) I.depot (ratPointToPlane q)
    rw [dist_comm I.depot (ratPointToPlane q)] at htri
    linarith [hdep_le p hp, hdep_le q hq]
  obtain ⟨_, ⟨px1, hpx1, hx1⟩, ⟨px2, hpx2, hx2⟩, ⟨py1, hpy1, hy1⟩, ⟨py2, hpy2, hy2⟩⟩ :=
    ratBox_spec x
  rw [ratBoxSpan_eq_max, Rat.cast_max]
  refine max_le ?_ ?_
  · have hd : ((ratBox x).1.2 - (ratBox x).1.1 : ℝ) ≤
        dist (ratPointToPlane px2) (ratPointToPlane px1) := by
      have hsub : ((ratBox x).1.2 - (ratBox x).1.1 : ℝ) = (px2.1 : ℝ) - (px1.1 : ℝ) := by
        rw [← hx2, ← hx1]
      rw [hsub, dist_eq_sqrt_plane]
      have hcoord : ratPointToPlane px2 0 = (px2.1 : ℝ) ∧ ratPointToPlane px1 0 = (px1.1 : ℝ) := by
        simp [ratPointToPlane_eq_mkPlane, mkPlane_zero]
      rw [hcoord.1, hcoord.2]
      calc (px2.1 : ℝ) - (px1.1 : ℝ)
          ≤ |(px2.1 : ℝ) - (px1.1 : ℝ)| := le_abs_self _
        _ = Real.sqrt (((px2.1 : ℝ) - (px1.1 : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (((px2.1 : ℝ) - (px1.1 : ℝ)) ^ 2 +
            (ratPointToPlane px2 1 - ratPointToPlane px1 1) ^ 2) :=
          Real.sqrt_le_sqrt
            (by linarith [sq_nonneg (ratPointToPlane px2 1 - ratPointToPlane px1 1)])
    have hcast : (((ratBox x).1.2 - (ratBox x).1.1 : ℚ) : ℝ) =
        ((ratBox x).1.2 : ℝ) - ((ratBox x).1.1 : ℝ) := by push_cast; rfl
    rw [hcast]
    exact hd.trans (hpair px2 px1 hpx2 hpx1)
  · have hd : ((ratBox x).2.2 - (ratBox x).2.1 : ℝ) ≤
        dist (ratPointToPlane py2) (ratPointToPlane py1) := by
      have hsub : ((ratBox x).2.2 - (ratBox x).2.1 : ℝ) = (py2.2 : ℝ) - (py1.2 : ℝ) := by
        rw [← hy2, ← hy1]
      rw [hsub, dist_eq_sqrt_plane]
      have hcoord : ratPointToPlane py2 1 = (py2.2 : ℝ) ∧ ratPointToPlane py1 1 = (py1.2 : ℝ) := by
        simp [ratPointToPlane_eq_mkPlane, mkPlane_one]
      rw [hcoord.1, hcoord.2]
      calc (py2.2 : ℝ) - (py1.2 : ℝ)
          ≤ |(py2.2 : ℝ) - (py1.2 : ℝ)| := le_abs_self _
        _ = Real.sqrt (((py2.2 : ℝ) - (py1.2 : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt ((ratPointToPlane py2 0 - ratPointToPlane py1 0) ^ 2 +
            ((py2.2 : ℝ) - (py1.2 : ℝ)) ^ 2) :=
          Real.sqrt_le_sqrt
            (by linarith [sq_nonneg (ratPointToPlane py2 0 - ratPointToPlane py1 0)])
    have hcast : (((ratBox x).2.2 - (ratBox x).2.1 : ℚ) : ℝ) =
        ((ratBox x).2.2 : ℝ) - ((ratBox x).2.1 : ℝ) := by push_cast; rfl
    rw [hcast]
    exact hd.trans (hpair py2 py1 hpy2 hpy1)

theorem ratBoxSpan_le_opt (x : RatCVRPInput) (hx : x.ValidNonneg) :
    (ratBoxSpan x : ℝ) ≤ opt (x.toInstance hx) := by
  obtain ⟨S, hS, hEq⟩ := exists_optimal (x.toInstance hx)
  rw [← hEq]
  exact ratBoxSpan_le_solCost x hx hS

theorem computableInPolyTime_ratBox :
    ComputableInPolyTime ratBox encCVRPInput
      (encPair (encPair encRat encRat) (encPair encRat encRat)) := by
  have hdep := ComputableInPolyTime.fst encRatPoint (encList encTerminal)
  have hterms := ComputableInPolyTime.snd encRatPoint (encList encTerminal)
  have hx0 : ComputableInPolyTime (fun x : RatCVRPInput => x.1.1) encCVRPInput encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp hdep
  have hy0 : ComputableInPolyTime (fun x : RatCVRPInput => x.1.2) encCVRPInput encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp hdep
  have hxs : ComputableInPolyTime (fun x : RatCVRPInput => x.2.map fun p => p.1.1)
      encCVRPInput (encList encRat) :=
    (ComputableInPolyTime.map
      ((ComputableInPolyTime.fst encRat encRat).comp
        (ComputableInPolyTime.fst encRatPoint encRat))).comp hterms
  have hys : ComputableInPolyTime (fun x : RatCVRPInput => x.2.map fun p => p.1.2)
      encCVRPInput (encList encRat) :=
    (ComputableInPolyTime.map
      ((ComputableInPolyTime.snd encRat encRat).comp
        (ComputableInPolyTime.fst encRatPoint encRat))).comp hterms
  have hscore : ComputableInPolyTime (fun p : RatCVRPInput × ℚ => p.2)
      (encPair encCVRPInput encRat) encRat :=
    ComputableInPolyTime.snd encCVRPInput encRat
  have hlt : ComputableInPolyTime (fun p : ℚ × ℚ => decide (p.1 < p.2))
      (encPair encRat encRat) encBool :=
    ComputableInPolyTime.rat_lt
  have hgt : ComputableInPolyTime (fun p : ℚ × ℚ => decide (p.2 < p.1))
      (encPair encRat encRat) encBool :=
    ComputableInPolyTime.rat_lt.comp
      ((ComputableInPolyTime.snd encRat encRat).prod (ComputableInPolyTime.fst encRat encRat))
  have hxMin := computableInPolyTime_argminBy (score := fun _ (q : ℚ) => q)
    (lt := fun a b => decide (a < b)) hxs hx0 hscore hlt
  have hxMax := computableInPolyTime_argminBy (score := fun _ (q : ℚ) => q)
    (lt := fun a b => decide (b < a)) hxs hx0 hscore hgt
  have hyMin := computableInPolyTime_argminBy (score := fun _ (q : ℚ) => q)
    (lt := fun a b => decide (a < b)) hys hy0 hscore hlt
  have hyMax := computableInPolyTime_argminBy (score := fun _ (q : ℚ) => q)
    (lt := fun a b => decide (b < a)) hys hy0 hscore hgt
  exact computableInPolyTime_congr ((hxMin.prod hxMax).prod (hyMin.prod hyMax)) fun _ => rfl

private theorem computableInPolyTime_ratMax :
    ComputableInPolyTime (fun p : ℚ × ℚ => if p.1 < p.2 then p.2 else p.1)
      (encPair encRat encRat) encRat :=
  computableInPolyTime_congr
    (ComputableInPolyTime.rat_lt.ite
      (ComputableInPolyTime.snd encRat encRat)
      (ComputableInPolyTime.fst encRat encRat))
    fun p => by simp

private theorem computableInPolyTime_ratDiff :
    ComputableInPolyTime (fun p : ℚ × ℚ => p.2 - p.1) (encPair encRat encRat) encRat :=
  ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.snd encRat encRat)
    (ComputableInPolyTime.fst encRat encRat)

theorem computableInPolyTime_ratBoxSpan :
    ComputableInPolyTime ratBoxSpan encCVRPInput encRat := by
  let encB := encPair (encPair encRat encRat) (encPair encRat encRat)
  have hdx := computableInPolyTime_ratDiff.comp
    (ComputableInPolyTime.fst (encPair encRat encRat) (encPair encRat encRat))
  have hdy := computableInPolyTime_ratDiff.comp
    (ComputableInPolyTime.snd (encPair encRat encRat) (encPair encRat encRat))
  have hspan : ComputableInPolyTime
      (fun b : (ℚ × ℚ) × (ℚ × ℚ) =>
        if b.1.2 - b.1.1 < b.2.2 - b.2.1 then b.2.2 - b.2.1 else b.1.2 - b.1.1) encB encRat :=
    computableInPolyTime_congr (computableInPolyTime_ratMax.comp (hdx.prod hdy)) fun _ => rfl
  exact computableInPolyTime_congr (hspan.comp computableInPolyTime_ratBox) fun _ => rfl

/-! ### Power-of-Two Bounding Square Size `L = 2^h` -/

/-- Exponent `h = (M_eps * n + 2).size` of the power-of-two grid bound `L = 2^h`. -/
@[expose] def gridLogL (M_eps n : ℕ) : ℕ :=
  (M_eps * n + 2).size

/-- Power-of-two bounding square half-width `L = 2 ^ (gridLogL M_eps n)`. -/
@[expose] def gridL (M_eps n : ℕ) : ℕ :=
  2 ^ gridLogL M_eps n

theorem gridL_spec (M_eps n : ℕ) :
    M_eps * n + 2 < gridL M_eps n ∧
      gridL M_eps n ≤ 2 * (M_eps * n + 2) ∧
      2 ≤ gridLogL M_eps n := by
  unfold gridL gridLogL
  have hlt : M_eps * n + 2 < 2 ^ (M_eps * n + 2).size := Nat.lt_size_self _
  have hpos : 0 < (M_eps * n + 2).size := Nat.size_pos.mpr (by omega)
  have hlo : 2 ^ ((M_eps * n + 2).size - 1) ≤ M_eps * n + 2 := Nat.lt_size.mp (by omega)
  have h2 : 2 ^ (M_eps * n + 2).size = 2 * 2 ^ ((M_eps * n + 2).size - 1) := by
    have : (M_eps * n + 2).size = ((M_eps * n + 2).size - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, Nat.mul_comm]
  have hsz2 : 2 ≤ (M_eps * n + 2).size := by
    by_contra h
    have hle1 : (M_eps * n + 2).size ≤ 1 := by omega
    have hpow : 2 ^ (M_eps * n + 2).size ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
    omega
  exact ⟨hlt, by omega, hsz2⟩

theorem computableInPolyTime_gridLogL (M_eps : ℕ) :
    ComputableInPolyTime (fun n : ℕ => gridLogL M_eps n) encUnary encUnary := by
  have htarget : ComputableInPolyTime (fun n : ℕ => M_eps * n + 2) encUnary encNat :=
    ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) M_eps)
        ComputableInPolyTime.unary_to_binary)
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encNat) 2)
  exact computableInPolyTime_congr (ComputableInPolyTime.binary_size.comp htarget) fun _ => rfl

theorem computableInPolyTime_gridL_binary (M_eps : ℕ) :
    ComputableInPolyTime (fun n : ℕ => gridL M_eps n) encUnary encNat :=
  computableInPolyTime_congr
    (ComputableInPolyTime.binary_two_pow.comp (computableInPolyTime_gridLogL M_eps))
    fun _ => rfl

/-- Polynomial-time binary-to-unary conversion given a unary polynomial upper bound `bound`. -/
theorem computableInPolyTime_nat_to_unary_of_le {γ : Type} {encIn : γ ↪ List Bool}
    {f bound : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encNat)
    (hbound : ComputableInPolyTime bound encIn encUnary)
    (hle : ∀ x, f x ≤ bound x) :
    ComputableInPolyTime f encIn encUnary := by
  have hrng : ComputableInPolyTime (fun x => List.range (bound x)) encIn (encList encUnary) :=
    ComputableInPolyTime.unary_range' hbound
  have hrng_bin : ComputableInPolyTime (fun x => List.range (bound x)) encIn (encList encNat) :=
    computableInPolyTime_congr
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrng)
      fun _ => by simp
  have hlt : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 < p.1))
      (encPair encNat encNat) encBool :=
    ComputableInPolyTime.binary_lt.comp
      ((ComputableInPolyTime.snd encNat encNat).prod (ComputableInPolyTime.fst encNat encNat))
  have hflt : ComputableInPolyTime
      (fun x => (List.range (bound x)).filter fun k => decide (k < f x)) encIn (encList encNat) :=
    ComputableInPolyTime.filterWith hlt hf hrng_bin
  have hlen : ComputableInPolyTime
      (fun x => ((List.range (bound x)).filter fun k => decide (k < f x)).length) encIn encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hflt
  refine computableInPolyTime_congr hlen fun x => ?_
  have hfilter_eq : ((List.range (bound x)).filter fun k => decide (k < f x)) =
      List.range (f x) := by
    have htake : ∀ m a, a ≤ m →
        ((List.range m).filter fun k => decide (k < a)) = List.range a := by
      intro m
      induction m with
      | zero => intro a ha; have ha0 : a = 0 := by omega
                rw [ha0]; simp
      | succ m ih =>
        intro a ha
        rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
        by_cases hlt : m < a
        · have ha_eq : a = m + 1 := by omega
          subst ha_eq
          have h1 : ((List.range m).filter fun k => decide (k < m + 1)) = List.range m := by
            rw [List.filter_eq_self]
            intro k hk; exact decide_eq_true (by have := List.mem_range.mp hk; omega)
          rw [h1]
          simp [List.range_succ]
        · have ham : a ≤ m := by omega
          simp [hlt, ih a ham]
    exact htake (bound x) (f x) (hle x)
  rw [hfilter_eq, List.length_range]

theorem computableInPolyTime_gridL_unary (M_eps : ℕ) :
    ComputableInPolyTime (fun n : ℕ => gridL M_eps n) encUnary encUnary := by
  have hbound : ComputableInPolyTime (fun n : ℕ => 2 * (M_eps * n + 2)) encUnary encUnary :=
    ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 2)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul'
          (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) M_eps)
          ComputableInPolyTime.id')
        (ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 2))
  exact computableInPolyTime_nat_to_unary_of_le
    (computableInPolyTime_gridL_binary M_eps) hbound fun n => (gridL_spec M_eps n).2.1

/-! ### Integer Grid Snapping and Exact Tour Distortion Bound -/

/-- Snaps a rational coordinate `c ∈ [cMin, cMin + B]` to `{0, ..., N_grid}`. -/
@[expose] def snapCoord (cMin B : ℚ) (N_grid : ℕ) (c : ℚ) : ℕ :=
  min N_grid (ratFloorNat ((c - cMin) * (N_grid : ℚ) / B))

/-- Snaps a rational point `p` to an integer grid point in `{0, ..., M_eps * x.2.length}²`. -/
@[expose] def snapPoint (M_eps : ℕ) (x : RatCVRPInput) (p : RatPoint) : ℕ × ℕ :=
  let b := ratBox x
  let B := ratBoxSpan x
  let N_grid := M_eps * x.2.length
  (snapCoord b.1.1 B N_grid p.1, snapCoord b.2.1 B N_grid p.2)

/-- Discretized demand `⌊d * 2n⌋₊ ∈ {0, ..., 2n}` (exact when `d` is a multiple of `1 / (2n)`). -/
@[expose] def snapDemand (n : ℕ) (d : ℚ) : ℕ :=
  ratFloorNat (d * ((2 * n : ℕ) : ℚ))

theorem snapDemand_eq (n : ℕ) (d : ℚ) :
    snapDemand n d = ratFloorNat (d * ((2 * n : ℕ) : ℚ)) := rfl

/-- Embeds an integer grid point `(u, v) : ℕ × ℕ` into `Plane = ℝ²`. -/
@[expose] noncomputable def natPtToPlane (p : ℕ × ℕ) : Plane :=
  mkPlane (p.1 : ℝ) (p.2 : ℝ)

theorem natPtToPlane_eq (p : ℕ × ℕ) : natPtToPlane p = mkPlane (p.1 : ℝ) (p.2 : ℝ) := rfl

/-- Scaled real point corresponding to integer grid coordinates `(u, v)`. -/
@[expose] noncomputable def gridPtToReal (xMin yMin cellSize : ℝ) (p : ℕ × ℕ) : Plane :=
  mkPlane (xMin + (p.1 : ℝ) * cellSize) (yMin + (p.2 : ℝ) * cellSize)

theorem dist_gridPtToReal (xMin yMin : ℝ) {cellSize : ℝ} (hc : 0 ≤ cellSize)
    (p q : ℕ × ℕ) :
    dist (gridPtToReal xMin yMin cellSize p) (gridPtToReal xMin yMin cellSize q) =
      cellSize * dist (natPtToPlane p) (natPtToPlane q) := by
  rw [dist_eq_sqrt_plane, dist_eq_sqrt_plane]
  simp only [gridPtToReal, natPtToPlane, mkPlane_zero, mkPlane_one]
  have h1 : ((xMin + (p.1 : ℝ) * cellSize) - (xMin + (q.1 : ℝ) * cellSize)) ^ 2 +
      ((yMin + (p.2 : ℝ) * cellSize) - (yMin + (q.2 : ℝ) * cellSize)) ^ 2 =
      cellSize ^ 2 * (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg cellSize), Real.sqrt_sq hc]

theorem snapPoint_le (M_eps : ℕ) (x : RatCVRPInput) (p : RatPoint) :
    (snapPoint M_eps x p).1 ≤ M_eps * x.2.length ∧
      (snapPoint M_eps x p).2 ≤ M_eps * x.2.length :=
  ⟨Nat.min_le_left _ _, Nat.min_le_left _ _⟩

theorem dist_snapPoint_le {M_eps : ℕ} (hM : 1 ≤ M_eps) (x : RatCVRPInput)
    (hpos : 0 < x.2.length) (hB : 0 < ratBoxSpan x)
    {p : RatPoint} (hp : p ∈ x.1 :: x.2.map Prod.fst) :
    let b := ratBox x
    let cellSize : ℝ := (ratBoxSpan x : ℝ) / ((M_eps * x.2.length : ℕ) : ℝ)
    dist (ratPointToPlane p)
      (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize (snapPoint M_eps x p)) ≤
      2 * cellSize := by
  intro b cellSize
  set N : ℕ := M_eps * x.2.length
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := Nat.mul_pos (by omega) hpos
    exact_mod_cast this
  have hBR : (0 : ℝ) < (ratBoxSpan x : ℝ) := by exact_mod_cast hB
  have hcs_pos : 0 < cellSize := div_pos hBR hN_pos
  have hcoord : ∀ (cMin c : ℚ), cMin ≤ c → c - cMin ≤ ratBoxSpan x →
      |(c : ℝ) - ((cMin : ℝ) + ((snapCoord cMin (ratBoxSpan x) N c : ℕ) : ℝ) * cellSize)| ≤
        cellSize := by
    intro cMin c hlo hhi
    set q : ℚ := (c - cMin) * (N : ℚ) / ratBoxSpan x
    have hq_nn : 0 ≤ q := div_nonneg (mul_nonneg (sub_nonneg.mpr hlo) (Nat.cast_nonneg N)) hB.le
    have hq_le : (q : ℝ) ≤ (N : ℝ) := by
      have hqR : (q : ℝ) = ((c : ℝ) - (cMin : ℝ)) * (N : ℝ) / (ratBoxSpan x : ℝ) := by
        dsimp only [q]; push_cast; rfl
      rw [hqR, div_le_iff₀ hBR]
      have hhiR : (c : ℝ) - (cMin : ℝ) ≤ (ratBoxSpan x : ℝ) := by exact_mod_cast hhi
      nlinarith
    obtain ⟨hfl_lo, hfl_hi⟩ := ratFloorNat_bounds hq_nn
    have hqR : (q : ℝ) = ((c : ℝ) - (cMin : ℝ)) / cellSize := by
      dsimp only [q, cellSize, N]; push_cast
      field_simp [hBR.ne', hN_pos.ne']
    have hsnap : snapCoord cMin (ratBoxSpan x) N c = ratFloorNat q := by
      unfold snapCoord
      have hleN : ratFloorNat q ≤ N := by exact_mod_cast hfl_lo.trans hq_le
      exact Nat.min_eq_right hleN
    rw [hsnap]
    rw [hqR, le_div_iff₀ hcs_pos] at hfl_lo
    rw [hqR, div_lt_iff₀ hcs_pos] at hfl_hi
    rw [abs_le]
    constructor <;> linarith
  have hmem := (ratBox_spec x).1 p hp
  have hx_hi : p.1 - b.1.1 ≤ ratBoxSpan x := by
    rw [ratBoxSpan_eq_max]; exact le_max_of_le_left (by linarith [hmem.2.1])
  have hy_hi : p.2 - b.2.1 ≤ ratBoxSpan x := by
    rw [ratBoxSpan_eq_max]; exact le_max_of_le_right (by linarith [hmem.2.2.2])
  have hx_err := hcoord b.1.1 p.1 hmem.1 hx_hi
  have hy_err := hcoord b.2.1 p.2 hmem.2.2.1 hy_hi
  have hle := dist_le_l1_plane (ratPointToPlane p)
    (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize (snapPoint M_eps x p))
  simp only [ratPointToPlane_eq_mkPlane, gridPtToReal, mkPlane_zero, mkPlane_one,
    snapPoint] at hle ⊢
  linarith

/-- Grid-unit CVRP tour cost for a list of terminal indices `t` on snapped integer coordinates. -/
@[expose] noncomputable def gridTourCost (M_eps : ℕ) (x : RatCVRPInput) (t : List ℕ) : ℝ :=
  tourCostPoints (natPtToPlane (snapPoint M_eps x x.1))
    (t.map fun i => natPtToPlane (snapPoint M_eps x (x.2.getD i (x.1, 0)).1))

theorem gridTourCost_eq (M_eps : ℕ) (x : RatCVRPInput) (t : List ℕ) :
    gridTourCost M_eps x t =
      tourCostPoints (natPtToPlane (snapPoint M_eps x x.1))
        (t.map fun i => natPtToPlane (snapPoint M_eps x (x.2.getD i (x.1, 0)).1)) := rfl

/-- Grid-unit CVRP solution cost for a solution `S` on snapped integer coordinates. -/
@[expose] noncomputable def gridSolCost (M_eps : ℕ) (x : RatCVRPInput) (S : CVRPSolution) : ℝ :=
  (S.map (gridTourCost M_eps x)).sum

theorem gridSolCost_eq (M_eps : ℕ) (x : RatCVRPInput) (S : CVRPSolution) :
    gridSolCost M_eps x S = (S.map (gridTourCost M_eps x)).sum := rfl

theorem gridTourCost_nonneg (M_eps : ℕ) (x : RatCVRPInput) (t : List ℕ) :
    0 ≤ gridTourCost M_eps x t :=
  tourCostPoints_nonneg _ _

theorem gridSolCost_nonneg (M_eps : ℕ) (x : RatCVRPInput) (S : CVRPSolution) :
    0 ≤ gridSolCost M_eps x S :=
  List.sum_nonneg fun r hr => by
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact gridTourCost_nonneg M_eps x t

private theorem walkCostPoints_scale (xMin yMin : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (a b : ℕ × ℕ) (l : List (ℕ × ℕ)),
      walkCostPoints (gridPtToReal xMin yMin c a) (l.map (gridPtToReal xMin yMin c))
        (gridPtToReal xMin yMin c b) =
        c * walkCostPoints (natPtToPlane a) (l.map natPtToPlane) (natPtToPlane b)
  | a, b, [] => by
    simp only [List.map_nil, walkCostPoints_nil]
    exact dist_gridPtToReal xMin yMin hc a b
  | a, b, p :: ps => by
    simp only [List.map_cons, walkCostPoints_cons, dist_gridPtToReal xMin yMin hc,
      walkCostPoints_scale xMin yMin hc p b ps]
    ring

private theorem tourCostPoints_scale (xMin yMin : ℝ) {c : ℝ} (hc : 0 ≤ c)
    (O : ℕ × ℕ) (l : List (ℕ × ℕ)) :
    tourCostPoints (gridPtToReal xMin yMin c O) (l.map (gridPtToReal xMin yMin c)) =
      c * tourCostPoints (natPtToPlane O) (l.map natPtToPlane) := by
  cases l with
  | nil => simp
  | cons p ps =>
    simp only [List.map_cons, tourCostPoints_cons]
    exact walkCostPoints_scale xMin yMin hc O O (p :: ps)

private theorem tourCostPoints_move_with_depot_le (O₁ O₂ : Plane) :
    ∀ (l₁ l₂ : List Plane), l₁.length = l₂.length →
      tourCostPoints O₁ l₁ ≤
        tourCostPoints O₂ l₂ + 2 * dist O₁ O₂ +
          2 * ((l₁.zip l₂).map fun p => dist p.1 p.2).sum
  | [], [], _ => by
    simp only [tourCostPoints_nil, List.zip_nil_right, List.map_nil, List.sum_nil, mul_zero,
      add_zero, zero_add]
    have := dist_nonneg (x := O₁) (y := O₂)
    linarith
  | x :: xs, y :: ys, hlen => by
    have htail : xs.length = ys.length := by simpa using hlen
    rw [tourCostPoints_cons, tourCostPoints_cons]
    have hwalk : ∀ (a₁ a₂ b₁ b₂ : Plane) (u v : List Plane), u.length = v.length →
        walkCostPoints a₁ u b₁ ≤
          walkCostPoints a₂ v b₂ + dist a₁ a₂ + dist b₁ b₂ +
            2 * ((u.zip v).map fun p => dist p.1 p.2).sum := by
      intro a₁ a₂ b₁ b₂ u
      induction u generalizing a₁ a₂ with
      | nil =>
        intro v hv
        cases v with
        | nil =>
          simp only [walkCostPoints_nil, List.zip_nil_right, List.map_nil, List.sum_nil,
            mul_zero, add_zero]
          have h1 := dist_triangle a₁ a₂ b₁
          have h2 := dist_triangle a₂ b₂ b₁
          rw [dist_comm b₂ b₁] at h2
          linarith
        | cons _ _ => simp at hv
      | cons p ps ih =>
        intro v hv
        cases v with
        | nil => simp at hv
        | cons q qs =>
          simp only [walkCostPoints_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
          have h1 := dist_triangle a₁ a₂ p
          have h2 := dist_triangle a₂ q p
          rw [dist_comm q p] at h2
          have hrec := ih p q qs (by simpa using hv)
          linarith
    have hw := hwalk O₁ O₂ O₁ O₂ (x :: xs) (y :: ys) hlen
    linarith

/-- Perturbation bound: for every feasible solution `S`, the exact Euclidean cost and the
integer-grid cost scaled by `B / (M_eps * n)` differ by at most `(8 / M_eps) * B`. -/
theorem abs_solCost_sub_gridSolCost_le {M_eps : ℕ} (hM : 1 ≤ M_eps)
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length) (hB : 0 < ratBoxSpan x)
    {S : CVRPSolution} (hS : Feasible (x.toInstance hx) S) :
    let cellSize : ℝ := (ratBoxSpan x : ℝ) / ((M_eps * x.2.length : ℕ) : ℝ)
    |solCost (x.toInstance hx) S - cellSize * gridSolCost M_eps x S| ≤
      (8 / (M_eps : ℝ)) * (ratBoxSpan x : ℝ) := by
  intro cellSize
  set I := x.toInstance hx
  set b := ratBox x
  have hN_pos : (0 : ℝ) < ((M_eps * x.2.length : ℕ) : ℝ) := by
    have : 0 < M_eps * x.2.length := Nat.mul_pos (by omega) hpos
    exact_mod_cast this
  have hBR : (0 : ℝ) < (ratBoxSpan x : ℝ) := by exact_mod_cast hB
  have hcs_pos : 0 < cellSize := div_pos hBR hN_pos
  have hdep_err : dist I.depot
      (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize (snapPoint M_eps x x.1)) ≤ 2 * cellSize :=
    dist_snapPoint_le hM x hpos hB List.mem_cons_self
  have hterm_err : ∀ i (hi : i < x.2.length),
      dist (I.posNat i)
        (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize
          (snapPoint M_eps x (x.2.getD i (x.1, 0)).1)) ≤ 2 * cellSize := by
    intro i hi
    rw [I.posNat_of_lt hi, getD_of_lt _ _ hi]
    exact dist_snapPoint_le hM x hpos hB
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x.2[i]'hi, List.getElem_mem hi, rfl⟩))
  -- Tour-level two-sided perturbation bound
  have htour_diff : ∀ t ∈ S,
      |tourCost I t - cellSize * gridTourCost M_eps x t| ≤
        (4 + 4 * (t.length : ℝ)) * cellSize := by
    intro t ht
    set O₂ := gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize (snapPoint M_eps x x.1)
    set l₁ := t.map I.posNat
    set l₂ := (t.map fun i => snapPoint M_eps x (x.2.getD i (x.1, 0)).1).map
      (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize)
    have hscale : tourCostPoints O₂ l₂ = cellSize * gridTourCost M_eps x t := by
      dsimp only [O₂, l₂, gridTourCost]
      rw [tourCostPoints_scale (b.1.1 : ℝ) (b.2.1 : ℝ) hcs_pos.le, List.map_map]
      rfl
    have hlen : l₁.length = l₂.length := by simp [l₁, l₂]
    have hzip12 : ((l₁.zip l₂).map fun p => dist p.1 p.2).sum ≤
        (t.length : ℝ) * (2 * cellSize) := by
      have hze : ((l₁.zip l₂).map fun p => dist p.1 p.2) =
          t.map fun i => dist (I.posNat i)
            (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize
              (snapPoint M_eps x (x.2.getD i (x.1, 0)).1)) := by
        refine List.ext_getElem (by simp [l₁, l₂]) fun k h1 h2 => by
          simp [l₁, l₂]
      rw [hze]
      have hle : (t.map fun i => dist (I.posNat i)
            (gridPtToReal (b.1.1 : ℝ) (b.2.1 : ℝ) cellSize
              (snapPoint M_eps x (x.2.getD i (x.1, 0)).1))).sum ≤
          (t.map fun _ => 2 * cellSize).sum :=
        List.sum_le_sum fun i hi => hterm_err i (hS.mem_lt ht hi)
      simpa [List.sum_replicate, nsmul_eq_mul] using hle
    have hzip21 : ((l₂.zip l₁).map fun p => dist p.1 p.2).sum ≤
        (t.length : ℝ) * (2 * cellSize) := by
      have hsym : ((l₂.zip l₁).map fun p => dist p.1 p.2) =
          ((l₁.zip l₂).map fun p => dist p.1 p.2) := by
        refine List.ext_getElem (by simp [l₁, l₂]) fun k h1 h2 => by
          simp only [List.getElem_map, List.getElem_zip]
          exact dist_comm _ _
      rw [hsym]; exact hzip12
    have hup := tourCostPoints_move_with_depot_le I.depot O₂ l₁ l₂ hlen
    have hdn := tourCostPoints_move_with_depot_le O₂ I.depot l₂ l₁ hlen.symm
    rw [dist_comm O₂ I.depot] at hdn
    rw [tourCost_eq, ← hscale]
    rw [abs_le]
    constructor <;> linarith
  -- Sum over all tours in `S`
  have hsum_abs : |solCost I S - cellSize * gridSolCost M_eps x S| ≤
      (S.map fun t => (4 + 4 * (t.length : ℝ)) * cellSize).sum := by
    rw [solCost_eq, gridSolCost, list_sum_mul_left_real, List.map_map]
    have hsub_sum : ∀ (L : List (List ℕ)) (f g : List ℕ → ℝ),
        (L.map f).sum - (L.map g).sum = (L.map fun t => f t - g t).sum := by
      intro L f g; induction L with
      | nil => simp
      | cons t ts ih => simp only [List.map_cons, List.sum_cons]; linarith [ih]
    have hdiff : (S.map (tourCost I)).sum -
          (S.map (fun t => cellSize * gridTourCost M_eps x t)).sum =
        (S.map fun t => tourCost I t - cellSize * gridTourCost M_eps x t).sum :=
      hsub_sum S (tourCost I) (fun t => cellSize * gridTourCost M_eps x t)
    dsimp only [Function.comp_def]
    rw [hdiff]
    have habs : ∀ (L : List (List ℕ)) (h : List ℕ → ℝ) (B : List ℕ → ℝ),
        (∀ t ∈ L, |h t| ≤ B t) → |(L.map h).sum| ≤ (L.map B).sum := by
      intro L h B hle; induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons]
        exact (abs_add_le _ _).trans (add_le_add (hle t List.mem_cons_self)
          (ih fun u hu => hle u (List.mem_cons_of_mem _ hu)))
    exact habs S _ _ htour_diff
  have hS_len : S.length ≤ x.2.length := hS.length_le
  have hS_flat : (S.map List.length).sum = x.2.length := by
    rw [← List.length_flatten, hS.covers_exact.length_eq, List.length_range]; rfl
  have hbound_sum : (S.map fun t => (4 + 4 * (t.length : ℝ)) * cellSize).sum =
      (4 * (S.length : ℝ) + 4 * (x.2.length : ℝ)) * cellSize := by
    have hlin : ∀ L : List (List ℕ),
        (L.map fun t => (4 + 4 * (t.length : ℝ)) * cellSize).sum =
          (4 * (L.length : ℝ) + 4 * ((L.map List.length).sum : ℝ)) * cellSize := by
      intro L; induction L with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
        ring
    rw [hlin S, hS_flat]
  have hS_lenR : (S.length : ℝ) ≤ (x.2.length : ℝ) := by exact_mod_cast hS_len
  have hM_pos : (0 : ℝ) < (M_eps : ℝ) := by exact_mod_cast hM
  have hn_pos : (0 : ℝ) < (x.2.length : ℝ) := by exact_mod_cast hpos
  have hfin : (4 * (S.length : ℝ) + 4 * (x.2.length : ℝ)) * cellSize ≤
      (8 / (M_eps : ℝ)) * (ratBoxSpan x : ℝ) := by
    have h1 : (4 * (S.length : ℝ) + 4 * (x.2.length : ℝ)) * cellSize ≤
        (8 * (x.2.length : ℝ)) * cellSize :=
      mul_le_mul_of_nonneg_right (by linarith) hcs_pos.le
    have h2 : (8 * (x.2.length : ℝ)) * cellSize = (8 / (M_eps : ℝ)) * (ratBoxSpan x : ℝ) := by
      dsimp only [cellSize]
      push_cast
      field_simp [hM_pos.ne', hn_pos.ne']
    linarith
  linarith

theorem computableInPolyTime_snapPoint (M_eps : ℕ) :
    ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => snapPoint M_eps p.1 p.2)
      (encPair encCVRPInput encRatPoint) (encPair encNat encNat) := by
  let encIn := encPair encCVRPInput encRatPoint
  have hX := ComputableInPolyTime.fst encCVRPInput encRatPoint
  have hP := ComputableInPolyTime.snd encCVRPInput encRatPoint
  have hbox := computableInPolyTime_ratBox.comp hX
  have hB := computableInPolyTime_ratBoxSpan.comp hX
  have hn_u : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => p.1.2.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encTerminal).comp
      ((ComputableInPolyTime.snd encRatPoint (encList encTerminal)).comp hX)
  have hN : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => M_eps * p.1.2.length)
      encIn encNat :=
    ComputableInPolyTime.binary_mul'
      (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) M_eps)
      (ComputableInPolyTime.unary_to_binary.comp hn_u)
  have hNR : ComputableInPolyTime
      (fun p : RatCVRPInput × RatPoint => ((M_eps * p.1.2.length : ℕ) : ℚ)) encIn encRat :=
    ComputableInPolyTime.rat_natCast.comp hN
  have hxmin : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => (ratBox p.1).1.1)
      encIn encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp
      ((ComputableInPolyTime.fst (encPair encRat encRat) (encPair encRat encRat)).comp hbox)
  have hymin : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => (ratBox p.1).2.1)
      encIn encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp
      ((ComputableInPolyTime.snd (encPair encRat encRat) (encPair encRat encRat)).comp hbox)
  have hpx : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => p.2.1) encIn encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp hP
  have hpy : ComputableInPolyTime (fun p : RatCVRPInput × RatPoint => p.2.2) encIn encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp hP
  have hfx : ComputableInPolyTime
      (fun p : RatCVRPInput × RatPoint =>
        ratFloorNat ((p.2.1 - (ratBox p.1).1.1) *
          ((M_eps * p.1.2.length : ℕ) : ℚ) / ratBoxSpan p.1))
      encIn encNat :=
    computableInPolyTime_ratFloorNat.comp
      (ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_sub' hpx hxmin) hNR) hB)
  have hfy : ComputableInPolyTime
      (fun p : RatCVRPInput × RatPoint =>
        ratFloorNat ((p.2.2 - (ratBox p.1).2.1) *
          ((M_eps * p.1.2.length : ℕ) : ℚ) / ratBoxSpan p.1))
      encIn encNat :=
    computableInPolyTime_ratFloorNat.comp
      (ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_sub' hpy hymin) hNR) hB)
  have hminNat : ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encNat encNat) encNat :=
    computableInPolyTime_congr
      (ComputableInPolyTime.binary_le.ite
        (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat))
      fun p => by
        by_cases h : p.1 ≤ p.2
        · simp [h]
        · simp [h]; omega
  have hcx := hminNat.comp (hN.prod hfx)
  have hcy := hminNat.comp (hN.prod hfy)
  exact computableInPolyTime_congr (hcx.prod hcy) fun _ => rfl

theorem computableInPolyTime_snapDemand :
    ComputableInPolyTime (fun p : ℕ × ℚ => snapDemand p.1 p.2)
      (encPair encNat encRat) encNat := by
  have hn := ComputableInPolyTime.fst encNat encRat
  have hd := ComputableInPolyTime.snd encNat encRat
  have h2n : ComputableInPolyTime (fun p : ℕ × ℚ => ((2 * p.1 : ℕ) : ℚ))
      (encPair encNat encRat) encRat :=
    ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.const (encIn := encPair encNat encRat) (encOut := encNat) 2) hn)
  exact computableInPolyTime_congr
    (computableInPolyTime_ratFloorNat.comp (ComputableInPolyTime.rat_mul' hd h2n))
    fun _ => rfl

/-! ### Exact Integer-Scaled Euclidean Distance Upper Bound on `ℕ × ℕ` -/

/-- Absolute difference `|a - b|` on natural numbers. -/
@[expose] def natAbsDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

theorem natAbsDiff_cast (a b : ℕ) :
    ((natAbsDiff a b : ℕ) : ℝ) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold natAbsDiff
  split_ifs with h
  · rw [Nat.cast_sub h]; ring
  · rw [Nat.cast_sub (Nat.le_of_not_le h)]

/-- Exact upper-bounding integer-scaled Euclidean distance on `ℕ × ℕ`:
returns `0` when `p = q`, and `⌊prec * dist p q⌋₊ + 1` otherwise. -/
@[expose] def natDistUpper (prec : ℕ) (p q : ℕ × ℕ) : ℕ :=
  if p = q then 0
  else
    let dx := natAbsDiff p.1 q.1
    let dy := natAbsDiff p.2 q.2
    Nat.sqrt (prec * prec * (dx * dx + dy * dy)) + 1

theorem natDistUpper_bounds (prec : ℕ) (p q : ℕ × ℕ) :
    (prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q) ≤ (natDistUpper prec p q : ℝ) ∧
      (natDistUpper prec p q : ℝ) ≤ (prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q) + 1 := by
  unfold natDistUpper
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    set dx := natAbsDiff p.1 q.1
    set dy := natAbsDiff p.2 q.2
    set N := prec * prec * (dx * dx + dy * dy)
    have hsq : ((prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q)) ^ 2 = (N : ℝ) := by
      rw [mul_pow, dist_eq_sqrt_plane, Real.sq_sqrt (by positivity)]
      simp only [natPtToPlane, mkPlane_zero, mkPlane_one]
      have hx : ((dx : ℕ) : ℝ) ^ 2 = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 := natAbsDiff_cast p.1 q.1
      have hy : ((dy : ℕ) : ℝ) ^ 2 = ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := natAbsDiff_cast p.2 q.2
      dsimp only [N]
      push_cast
      rw [← hx, ← hy]
      ring
    have hnn : 0 ≤ (prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q) := by positivity
    have hloN : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have hhiN : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    have hloR : ((Nat.sqrt N : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have : ((Nat.sqrt N : ℝ)) ^ 2 = ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) := by push_cast; ring
      rw [this]; exact_mod_cast hloN
    have hhiR : (N : ℝ) < ((Nat.sqrt N : ℝ) + 1) ^ 2 := by
      have : ((Nat.sqrt N : ℝ) + 1) ^ 2 = (((Nat.sqrt N + 1) * (Nat.sqrt N + 1) : ℕ) : ℝ) := by
        push_cast; ring
      rw [this]; exact_mod_cast hhiN
    have hsqrt_le : (Nat.sqrt N : ℝ) ≤ (prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q) := by
      nlinarith
    have hlt_succ : (prec : ℝ) * dist (natPtToPlane p) (natPtToPlane q) < (Nat.sqrt N : ℝ) + 1 := by
      nlinarith
    push_cast
    exact ⟨hlt_succ.le, by linarith⟩

theorem computableInPolyTime_natAbsDiff :
    ComputableInPolyTime (fun p : ℕ × ℕ => natAbsDiff p.1 p.2) (encPair encNat encNat) encNat :=
  computableInPolyTime_congr
    (ComputableInPolyTime.binary_le.ite
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.snd encNat encNat) (ComputableInPolyTime.fst encNat encNat))
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)))
    fun p => by unfold natAbsDiff; simp

theorem computableInPolyTime_natDistUpper :
    ComputableInPolyTime (fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => natDistUpper p.1 p.2.1 p.2.2)
      (encPair encNat (encPair (encPair encNat encNat) (encPair encNat encNat))) encNat := by
  let encPt := encPair encNat encNat
  let encIn := encPair encNat (encPair encPt encPt)
  have hprec := ComputableInPolyTime.fst encNat (encPair encPt encPt)
  have hp := (ComputableInPolyTime.fst encPt encPt).comp
    (ComputableInPolyTime.snd encNat (encPair encPt encPt))
  have hq := (ComputableInPolyTime.snd encPt encPt).comp
    (ComputableInPolyTime.snd encNat (encPair encPt encPt))
  have hp1 := (ComputableInPolyTime.fst encNat encNat).comp hp
  have hp2 := (ComputableInPolyTime.snd encNat encNat).comp hp
  have hq1 := (ComputableInPolyTime.fst encNat encNat).comp hq
  have hq2 := (ComputableInPolyTime.snd encNat encNat).comp hq
  have hnatEq : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 = p.2))
      (encPair encNat encNat) encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.bool_and'
        ComputableInPolyTime.binary_le
        (ComputableInPolyTime.binary_le.comp
          ((ComputableInPolyTime.snd encNat encNat).prod
            (ComputableInPolyTime.fst encNat encNat))))
      fun p => by
        by_cases h : p.1 = p.2
        · simp [h]
        · rcases lt_or_gt_of_ne h with h1 | h2
          · have hnot : ¬ p.2 ≤ p.1 := by omega
            simp [h, hnot]
          · have hnot : ¬ p.1 ≤ p.2 := by omega
            simp [h, hnot]
  have heq : ComputableInPolyTime
      (fun p : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) => decide (p.2.1 = p.2.2)) encIn encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.bool_and'
        (hnatEq.comp (hp1.prod hq1))
        (hnatEq.comp (hp2.prod hq2)))
      fun p => by
        rcases p with ⟨_, ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩
        simp [Prod.mk.injEq]
  have hdx := computableInPolyTime_natAbsDiff.comp (hp1.prod hq1)
  have hdy := computableInPolyTime_natAbsDiff.comp (hp2.prod hq2)
  have harg := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' hprec hprec)
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul' hdx hdx)
      (ComputableInPolyTime.binary_mul' hdy hdy))
  have hval := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_sqrt' harg)
    (ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 1)
  have h0 := ComputableInPolyTime.const (encIn := encIn) (encOut := encNat) 0
  exact computableInPolyTime_congr (heq.ite h0 hval) fun p => by
    unfold natDistUpper; simp

end Papers.arxiv_2209_05520
