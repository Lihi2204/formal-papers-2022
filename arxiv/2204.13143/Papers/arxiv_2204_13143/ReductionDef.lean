module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah Miller Hillberg, Erik Krohn, Alex
   Pahlow, "On the Complexity of Half-Guarding Monotone Polygons", arXiv:2204.13143,
   https://arxiv.org/abs/2204.13143. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13143.Visibility
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Tactic.PolyTime
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# NP-Hardness Decision Problem and Polynomial-Time 3-SAT Reduction (`arXiv:2204.13143`)

Defines the decision problem `MonotoneHalfGuardProblem` for point half-guarding `$x$-monotone`
simple polygons (Section 3, Theorem 5, `main.tex:273-401`), its canonical binary encoding
`encMonotoneHalfGuardInstance`, and the exact rational coordinate reduction `reduceThreeSAT` from
`Cslib.Complexity.ThreeSAT`, proving `ComputableInPolyTime reduceThreeSAT`.

## Main definitions

* `Papers.arxiv_2204_13143.encMonotoneHalfGuardInstance`: canonical binary encoding of
  rational polygon vertex lists paired with a guard budget.
* `Papers.arxiv_2204_13143.MonotoneHalfGuardProblem`: decision problem for point half-guarding
  `$x$-monotone` simple polygons.
* `Papers.arxiv_2204_13143.reduceThreeSAT`: polynomial-time many-one reduction from `ThreeSAT`.

## Main results

* `Papers.arxiv_2204_13143.mem_monotoneHalfGuardProblem_of_chains`
* `Papers.arxiv_2204_13143.yesInstanceQ_mem`, `noInstanceQ_not_mem`
* `Papers.arxiv_2204_13143.computableInPolyTime_reduceThreeSAT`
-/

public section

namespace Papers.arxiv_2204_13143

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

/-! ### Decision Problem and Canonical Binary Encoding -/

/-- Canonical binary encoding of a rational polygon vertex list paired with a guard budget. -/
@[expose] def encMonotoneHalfGuardInstance : (List (ℚ × ℚ) × ℕ) ↪ List Bool :=
  encPair (encList (encPair encRat encRat)) encNat

/-- Coordinate embedding `ℚ × ℚ → ℝ × ℝ`. -/
@[expose] def qToR (p : ℚ × ℚ) : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))

theorem qToR_eq (p : ℚ × ℚ) : qToR p = ((p.1 : ℝ), (p.2 : ℝ)) := rfl

/-- Decision problem for point half-guarding `$x$-monotone` simple polygons (Theorem 5):
given rational polygon vertices `vs : List (ℚ × ℚ)` and guard budget `k : ℕ`, decide whether
`vs` defines an `$x$-monotone` simple polygon `P` admitting a point half-guard cover of size
at most `k`. -/
def MonotoneHalfGuardProblem : Set (List (ℚ × ℚ) × ℕ) :=
  {inst | ∃ (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
      (hnum : P.numVertices = inst.1.length),
    (∀ (i : Fin P.numVertices),
      P.toPolygon i =
        let v := inst.1[i.val]'(hnum ▸ i.isLt)
        mkPlane (v.1 : ℝ) (v.2 : ℝ)) ∧
    IsXMonotone P ∧
    ∃ G : Finset (EuclideanSpace ℝ (Fin 2)), G.card ≤ inst.2 ∧ IsHalfGuardCover P G}

theorem mem_monotoneHalfGuardProblem_iff {vs : List (ℚ × ℚ)} {k : ℕ} :
    (vs, k) ∈ MonotoneHalfGuardProblem ↔
      ∃ (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
          (hnum : P.numVertices = vs.length),
        (∀ (i : Fin P.numVertices),
          P.toPolygon i =
            let v := vs[i.val]'(hnum ▸ i.isLt)
            mkPlane (v.1 : ℝ) (v.2 : ℝ)) ∧
        IsXMonotone P ∧
        ∃ G : Finset (EuclideanSpace ℝ (Fin 2)), G.card ≤ k ∧ IsHalfGuardCover P G := by
  rfl

/-- Bridge lemma: if `vs : List (ℚ × ℚ)` embeds to the vertex list `C.vertList` of
`C : XMonotoneChains`, then `(vs, k) ∈ MonotoneHalfGuardProblem` iff `C.toSimplePolygon`
admits a point half-guard cover of cardinality at most `k`. -/
theorem mem_monotoneHalfGuardProblem_of_chains {C : XMonotoneChains} {vs : List (ℚ × ℚ)} {k : ℕ}
    (hvs : vs.map qToR = C.vertList) :
    (vs, k) ∈ MonotoneHalfGuardProblem ↔
      ∃ G : Finset (EuclideanSpace ℝ (Fin 2)),
        G.card ≤ k ∧ IsHalfGuardCover C.toSimplePolygon G := by
  rw [mem_monotoneHalfGuardProblem_iff]
  have hlen : C.vertList.length = vs.length := by rw [← hvs, List.length_map]
  constructor
  · rintro ⟨P, hnum, hverts, -, G, hGcard, hGcov⟩
    have hbdy : P.toPolygon.boundary ℝ = C.toSimplePolygon.toPolygon.boundary ℝ := by
      have hnumC : C.toSimplePolygon.numVertices = vs.length := by
        rw [C.toSimplePolygon_numVertices, hlen]
      ext p
      rw [Polygon.mem_boundary_iff, Polygon.mem_boundary_iff]
      have hvert_eq : ∀ (i : Fin P.numVertices),
          P.toPolygon i = C.toSimplePolygon.toPolygon ⟨i.val, by omega⟩ := by
        intro i
        rw [hverts i, C.toSimplePolygon_apply]
        have hi : i.val < vs.length := by omega
        have hget : C.vertList[i.val]'(by omega) = qToR vs[i.val] := by
          simp only [← hvs, List.getElem_map]
        simp only [hget, qToR]
      have hrot_eq : ∀ (i : Fin P.numVertices),
          (finRotate P.numVertices i).val =
            (finRotate C.toSimplePolygon.numVertices ⟨i.val, by omega⟩).val := by
        intro i
        have hne1 : P.numVertices ≠ 0 := by
          have := C.three_le_length_vertList; omega
        have hne2 : C.toSimplePolygon.numVertices ≠ 0 := by
          have := C.three_le_length_vertList; omega
        simp only [finRotate_apply, Fin.val_add, Fin.val_one', hnum, hnumC]
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        change p ∈ affineSegment ℝ (C.toSimplePolygon.toPolygon ⟨i.val, by omega⟩)
          (C.toSimplePolygon.toPolygon (finRotate C.toSimplePolygon.numVertices ⟨i.val, by omega⟩))
        change p ∈ affineSegment ℝ (P.toPolygon i) (P.toPolygon (finRotate P.numVertices i)) at hi
        rw [← hvert_eq i]
        have h2 : P.toPolygon (finRotate P.numVertices i) =
            C.toSimplePolygon.toPolygon
              (finRotate C.toSimplePolygon.numVertices ⟨i.val, by omega⟩) := by
          rw [hvert_eq (finRotate P.numVertices i)]
          congr 1; ext; exact hrot_eq i
        rwa [← h2]
      · rintro ⟨j, hj⟩
        refine ⟨⟨j.val, by omega⟩, ?_⟩
        change p ∈ affineSegment ℝ (P.toPolygon ⟨j.val, by omega⟩)
          (P.toPolygon (finRotate P.numVertices ⟨j.val, by omega⟩))
        change p ∈ affineSegment ℝ (C.toSimplePolygon.toPolygon j)
          (C.toSimplePolygon.toPolygon (finRotate C.toSimplePolygon.numVertices j)) at hj
        rw [hvert_eq ⟨j.val, by omega⟩]
        have h2 : P.toPolygon (finRotate P.numVertices ⟨j.val, by omega⟩) =
            C.toSimplePolygon.toPolygon (finRotate C.toSimplePolygon.numVertices j) := by
          rw [hvert_eq (finRotate P.numVertices ⟨j.val, by omega⟩)]
          congr 1; ext; exact hrot_eq ⟨j.val, by omega⟩
        rw [h2]; exact hj
    have hreg : polygonRegion P = polygonRegion C.toSimplePolygon := by
      rw [polygonRegion_eq_filledHull, polygonRegion_eq_filledHull, hbdy]
    refine ⟨G, hGcard, ?_⟩
    rw [isHalfGuardCover_iff] at hGcov ⊢
    refine ⟨fun g hg ↦ hreg ▸ hGcov.1 g hg, fun q hq ↦ ?_⟩
    obtain ⟨g, hg, hsees⟩ := hGcov.2 q (hreg.symm ▸ hq)
    rw [halfSees_iff, hreg] at hsees
    exact ⟨g, hg, (halfSees_iff _ _ _).mpr hsees⟩
  · rintro ⟨G, hGcard, hGcov⟩
    refine ⟨C.toSimplePolygon, by rw [C.toSimplePolygon_numVertices, hlen], fun i ↦ ?_,
      C.toSimplePolygon_isXMonotone, G, hGcard, hGcov⟩
    rw [C.toSimplePolygon_apply]
    have hi : i.val < vs.length := by
      have hlt := i.isLt
      have hnv := C.toSimplePolygon_numVertices
      omega
    have hget : C.vertList[i.val]'(by rw [← C.toSimplePolygon_numVertices]; exact i.isLt) =
        qToR (vs[i.val]'hi) := by
      simp only [← hvs, List.getElem_map]
    simp only [hget, qToR]

/-! ### Canonical Small YES and NO Instances for Degenerate Inputs -/

/-- Canonical convex diamond polygon `(0,0) - (1,-1) - (2,0) - (1,1)` over `ℚ`. -/
@[expose] def diamondVertsQ : List (ℚ × ℚ) := [(0, 0), (1, -1), (2, 0), (1, 1)]

/-- Canonical YES instance: diamond with guard budget `1`. -/
@[expose] def yesInstanceQ : List (ℚ × ℚ) × ℕ := (diamondVertsQ, 1)

/-- Canonical NO instance: diamond with guard budget `0`. -/
@[expose] def noInstanceQ : List (ℚ × ℚ) × ℕ := (diamondVertsQ, 0)

/-- The diamond as `XMonotoneChains`. -/
private noncomputable def diamondChains : XMonotoneChains where
  floor := [(0, 0), (1, -1), (2, 0)]
  ceil := [(0, 0), (1, 1), (2, 0)]
  floor_two_le := by simp
  ceil_two_le := by simp
  floor_sorted := by simp
  ceil_sorted := by simp
  left_eq := rfl
  right_eq := rfl
  floor_lt_ceil := by
    intro x h1 h2
    simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton] at h1 h2
    rw [evalPL_eq_evalPLField, evalPL_eq_evalPLField]
    by_cases hx : x ≤ 1
    · rw [evalPLField_cons_cons_le (0, 0) (1, -1) [(2, 0)] hx,
        evalPLField_cons_cons_le (0, 0) (1, 1) [(2, 0)] hx]
      linarith
    · have hx' : 1 < x := lt_of_not_ge hx
      rw [evalPLField_cons_cons_gt (0, 0) (1, -1) [(2, 0)] hx',
        evalPLField_cons_cons_gt (0, 0) (1, 1) [(2, 0)] hx',
        evalPLField_cons_cons_le (1, -1) (2, 0) [] h2.le,
        evalPLField_cons_cons_le (1, 1) (2, 0) [] h2.le]
      linarith

private theorem diamondVertsQ_map_eq : diamondVertsQ.map qToR = diamondChains.vertList := by
  rw [diamondChains.vertList_eq]
  simp [diamondVertsQ, diamondChains, qToR]

private theorem diamondChains_xL : diamondChains.xL = 0 := by
  rw [XMonotoneChains.xL_eq, XMonotoneChains.leftPt_eq_floor_head]; rfl

private theorem diamondChains_xR : diamondChains.xR = 2 := by
  rw [XMonotoneChains.xR_eq, XMonotoneChains.rightPt_eq_floor_getLast]; rfl

theorem yesInstanceQ_mem : yesInstanceQ ∈ MonotoneHalfGuardProblem := by
  rw [yesInstanceQ, mem_monotoneHalfGuardProblem_of_chains diamondVertsQ_map_eq]
  refine ⟨{mkPlane 0 0}, by simp, ?_⟩
  rw [isHalfGuardCover_iff]
  have hreg := diamondChains.polygonRegion_toSimplePolygon
  have hg_reg : mkPlane 0 0 ∈ diamondChains.region := by
    rw [diamondChains.mem_region_iff, diamondChains_xL, diamondChains_xR, mkPlane_zero, mkPlane_one]
    refine ⟨le_rfl, by norm_num, ?_, ?_⟩
    · rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      rw [evalPLField_cons_cons_le (0, 0) (1, -1) [(2, 0)] (by norm_num)]; norm_num
    · rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      rw [evalPLField_cons_cons_le (0, 0) (1, 1) [(2, 0)] (by norm_num)]; norm_num
  refine ⟨fun g hg ↦ by
    simp only [Finset.mem_singleton] at hg; rw [hg, hreg]; exact hg_reg, fun q hq ↦ ?_⟩
  refine ⟨mkPlane 0 0, Finset.mem_singleton_self _, ?_⟩
  rw [hreg] at hq
  have hqb := diamondChains.mem_region_iff.mp hq
  have hx0 : 0 ≤ q 0 := by rw [← diamondChains_xL]; exact hqb.1
  have hx2 : q 0 ≤ 2 := by rw [← diamondChains_xR]; exact hqb.2.1
  rcases eq_or_lt_of_le hx0 with heq | hlt
  · exact halfSees_same_x diamondChains.toSimplePolygon_isXMonotone
      (hreg ▸ hg_reg) (hreg ▸ hq) (by simp [heq])
  · rw [halfSees_iff_vertices diamondChains hg_reg hq (by simpa using hlt)]
    have hfl_eval : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → diamondChains.floorFun x = |x - 1| - 1 := by
      intro x hx1 hx2'
      rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      by_cases h : x ≤ 1
      · rw [evalPLField_cons_cons_le (0, 0) (1, -1) [(2, 0)] h, abs_of_nonpos (by linarith)]; ring
      · have h' : 1 < x := lt_of_not_ge h
        rw [evalPLField_cons_cons_gt (0, 0) (1, -1) [(2, 0)] h',
          evalPLField_cons_cons_le (1, -1) (2, 0) [] hx2', abs_of_pos (by linarith)]; ring
    have hcl_eval : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → diamondChains.ceilFun x = 1 - |x - 1| := by
      intro x hx1 hx2'
      rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      by_cases h : x ≤ 1
      · rw [evalPLField_cons_cons_le (0, 0) (1, 1) [(2, 0)] h, abs_of_nonpos (by linarith)]; ring
      · have h' : 1 < x := lt_of_not_ge h
        rw [evalPLField_cons_cons_gt (0, 0) (1, 1) [(2, 0)] h',
          evalPLField_cons_cons_le (1, 1) (2, 0) [] hx2', abs_of_pos (by linarith)]; ring
    have hq_lo : |q 0 - 1| - 1 ≤ q 1 := by rw [← hfl_eval (q 0) hx0 hx2]; exact hqb.2.2.1
    have hq_hi : q 1 ≤ 1 - |q 0 - 1| := by rw [← hcl_eval (q 0) hx0 hx2]; exact hqb.2.2.2
    constructor
    · intro v hv h1 h2
      simp only [diamondChains, List.mem_cons, List.not_mem_nil, or_false] at hv
      simp only [mkPlane_zero] at h1 h2
      rcases hv with rfl | rfl | rfl
      · linarith
      · have hq1_le : q 1 ≥ q 0 - 2 := by
          have := le_abs_self (q 0 - 1); linarith
        have hq0_pos : 0 < q 0 := by linarith
        have hdiv : -1 ≤ q 1 / q 0 := (le_div_iff₀ hq0_pos).mpr (by linarith)
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
        have : 0 + (q 1 - 0) * ((1 - 0) / (q 0 - 0)) = q 1 / q 0 := by ring
        linarith
      · linarith
    · intro u hu h1 h2
      simp only [diamondChains, List.mem_cons, List.not_mem_nil, or_false] at hu
      simp only [mkPlane_zero] at h1 h2
      rcases hu with rfl | rfl | rfl
      · linarith
      · have hq1_le : q 1 ≤ 2 - q 0 := by
          have := le_abs_self (q 0 - 1); linarith
        have hq0_pos : 0 < q 0 := by linarith
        have hdiv : q 1 / q 0 ≤ 1 := (div_le_iff₀ hq0_pos).mpr (by linarith)
        simp only [lineHeight_eq, mkPlane_zero, mkPlane_one]
        have : 0 + (q 1 - 0) * ((1 - 0) / (q 0 - 0)) = q 1 / q 0 := by ring
        linarith
      · linarith

theorem noInstanceQ_not_mem : noInstanceQ ∉ MonotoneHalfGuardProblem := by
  rw [noInstanceQ, mem_monotoneHalfGuardProblem_of_chains diamondVertsQ_map_eq]
  rintro ⟨G, hcard, hcov⟩
  have hGempty : G = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
  rw [hGempty, isHalfGuardCover_iff] at hcov
  have hmem : mkPlane 0 0 ∈ polygonRegion diamondChains.toSimplePolygon := by
    rw [diamondChains.polygonRegion_toSimplePolygon, diamondChains.mem_region_iff,
      diamondChains_xL, diamondChains_xR, mkPlane_zero, mkPlane_one]
    refine ⟨le_rfl, by norm_num, ?_, ?_⟩
    · rw [XMonotoneChains.floorFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      rw [evalPLField_cons_cons_le (0, 0) (1, -1) [(2, 0)] (by norm_num)]; norm_num
    · rw [XMonotoneChains.ceilFun_eq, evalPL_eq_evalPLField]; dsimp only [diamondChains]
      rw [evalPLField_cons_cons_le (0, 0) (1, 1) [(2, 0)] (by norm_num)]; norm_num
  obtain ⟨g, hg, -⟩ := hcov.2 (mkPlane 0 0) hmem
  exact Finset.notMem_empty g hg

/-! ### Exact Rational Reduction Coordinates (`Section 3`, `main.tex:273-401`) -/

/-- Horizontal gadget spacing `W = 2000 * n`. -/
@[expose] def redW (n : ℕ) : ℚ := 2000 * (n : ℚ)

/-- Base polygon half-height `H = 20000 * n ^ 2`. -/
@[expose] def redH (n : ℕ) : ℚ := 20000 * (n : ℚ) * (n : ℚ)

/-- Start-zone horizontal scale `X₀ = 20000 * n ^ 2`. -/
@[expose] def redX0 (n : ℕ) : ℚ := 20000 * (n : ℚ) * (n : ℚ)

/-- Parabolic floor elevation quantum `α = 1 / (100 * n ^ 2)`. -/
@[expose] def redAlpha (n : ℕ) : ℚ := 1 / (100 * (n : ℚ) * (n : ℚ))

/-- Slope perturbation `δ_H = α / 10000`. -/
@[expose] def redDeltaH (n : ℕ) : ℚ := redAlpha n / 10000

/-- Pocket width `η = α / (10^8 * n ^ 2)`. -/
@[expose] def redEta (n : ℕ) : ℚ := redAlpha n / (100000000 * (n : ℚ) * (n : ℚ))

/-- Horizontal offset `X(k) = X₀ - k * W`. -/
@[expose] def redXOf (n k : ℕ) : ℚ := redX0 n - (k : ℚ) * redW n

/-- Pinhole spacing `S_pin = X₀ + X(n - 1) - 600 * n`. -/
@[expose] def redSPin (n : ℕ) : ℚ := redX0 n + redXOf n (n - 1) - 600 * (n : ℚ)

/-- `r`-th pinhole `x`-coordinate `P(r) = r * S_pin` (`r = 0, ..., m - 1`). -/
@[expose] def redPOf (n r : ℕ) : ℚ := (r : ℚ) * redSPin n

/-- Variable index at slot `k` of round `r` (`0`-indexed: even `r` reverses variable order). -/
@[expose] def redVarAt (n r k : ℕ) : ℕ := if r % 2 = 0 then n - 1 - k else k

/-- Check whether literal `(v, isPos)` occurs in clause `r` of `ψ`. -/
@[expose] def redLitInClause (ψ : CNF ℕ) (r v : ℕ) (isPos : Bool) : Bool :=
  (ψ.getD r []).any fun l ↦ (l.1 == v) && (l.2 == isPos)

/-- Polarity-aware local-to-global point embedding: floor rounds (`r % 2 = 0`) keep `y`,
ceiling rounds (`r % 2 = 1`) negate `y`. -/
@[expose] def redPtQ (r : ℕ) (x yl : ℚ) : ℚ × ℚ :=
  (x, if r % 2 = 0 then yl else -yl)

/-- Leftmost polygon vertex `(-X₀ - 1000, -H)`. -/
@[expose] def redLeftPtQ (n : ℕ) : ℚ × ℚ := (-redX0 n - 1000, -redH n)

/-- Starting-zone ceiling vertices for variable `k` (`3` vertices). -/
@[expose] def startCeilQ (n k : ℕ) : List (ℚ × ℚ) :=
  let Xk := redXOf n k
  let xk := -Xk
  let H := redH n
  let eta := redEta n
  let hF := H * Xk / (Xk - 600 * (n : ℚ))
  [(xk, hF), (xk + eta, hF + 50 * H * eta), (xk + 2 * eta, hF)]

/-- Starting-zone floor vertices for variable `k` (`3` vertices). -/
@[expose] def startFloorQ (n k : ℕ) : List (ℚ × ℚ) :=
  let xk := -redXOf n k
  let H := redH n
  let eta := redEta n
  let slopeB := 2 * H / 100
  [(xk + 100, -H), (xk + 100 + eta, -H - slopeB * eta), (xk + 100 + 2 * eta, -H)]

/-- Anchor vertices on the main chain of round `r` (`2` vertices). -/
@[expose] def anchorMainQ (n r : ℕ) : List (ℚ × ℚ) :=
  let P := redPOf n r
  let H := redH n
  let alpha := redAlpha n
  let eta := redEta n
  let yAnc := -H + 2 * alpha * (n : ℚ) * (n : ℚ)
  [redPtQ r P yAnc, redPtQ r (P + eta) (yAnc - 50 * H * eta)]

/-- Anchor and pinhole vertices on the opposite chain of round `r` (`4` vertices). -/
@[expose] def anchorOppQ (n r : ℕ) : List (ℚ × ℚ) :=
  let P := redPOf n r
  let H := redH n
  let alpha := redAlpha n
  let eta := redEta n
  let nQ : ℚ := (n : ℚ)
  let yAnc := -H + 2 * alpha * nQ * nQ
  let slopeAncOpp := (-60 * nQ - yAnc) / (100 * nQ)
  [redPtQ r P (30 * nQ),
   redPtQ r (P + 100 * nQ) (-60 * nQ),
   redPtQ r (P + 100 * nQ + eta) (-60 * nQ + slopeAncOpp * eta),
   redPtQ r (P + 100 * nQ + 2 * eta) (-60 * nQ)]

/-- Source coordinates `(sxT, syT)` and `(sxF, syF)` feeding gadget `(r, k)` from the previous
round (or starting zone when `r = 0`), in round-`r` local vertical orientation. -/
@[expose] def gadgetSrcQ (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let v := redVarAt n r k
  let H := redH n
  let alpha := redAlpha n
  let nQ : ℚ := (n : ℚ)
  if r = 0 then
    let Xv := redXOf n v
    ((-Xv, H), (-Xv, H * Xv / (Xv - 600 * nQ)))
  else
    let kp := n - 1 - k
    let bxp := redPOf n (r - 1) + redXOf n (n - 1 - kp) - 600 * nQ
    let byp := -H + alpha * ((n - kp : ℕ) : ℚ) * ((n - kp : ℕ) : ℚ)
    let dTp := if redLitInClause ψ (r - 1) v true then
        alpha * ((n - kp : ℕ) : ℚ) / 2 else 0
    ((bxp, -(byp + dTp)), (bxp + 600 * nQ, -byp))

/-- Main-chain vertices of variable gadget `(r, k)` (`7` vertices: `xT, pD, xv11, pE, xF, pF,
xv14`). -/
@[expose] def gadgetMainQ (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : List (ℚ × ℚ) :=
  let v := redVarAt n r k
  let P := redPOf n r
  let H := redH n
  let alpha := redAlpha n
  let eta := redEta n
  let nQ : ℚ := (n : ℚ)
  let nkQ : ℚ := ((n - k : ℕ) : ℚ)
  let bx := P + redXOf n (n - 1 - k) - 600 * nQ
  let by0 := -H + alpha * nkQ * nkQ
  let dT := if redLitInClause ψ r v true then alpha * nkQ / 2 else 0
  let yT := by0 + dT
  let yF := by0
  let src := gadgetSrcQ n ψ r k
  let sxT := src.1.1
  let syT := src.1.2
  let sxF := src.2.1
  let syF := src.2.2
  let sD := (syF - yT) / (bx - sxF)
  let sF := (syT - yF) / (bx + 600 * nQ - sxT)
  let xv1 := bx + 1
  let yv1 := by0 + 6000 * nQ * nQ
  let xv11 := bx + 600 * nQ - 1
  let yv11 := by0 - 500 * nQ
  let sE := (yv1 - yv11) / (xv11 - xv1)
  let xF := bx + 600 * nQ
  let xv14 := bx + 605 * nQ
  let yv14 := if redLitInClause ψ r v false then yF - alpha * nkQ / 100 else yF
  [redPtQ r bx yT,
   redPtQ r (bx + eta) (yT - sD * eta),
   redPtQ r xv11 yv11,
   redPtQ r (xv11 + eta) (yv11 - sE * eta),
   redPtQ r xF yF,
   redPtQ r (xF + eta) (yF - sF * eta),
   redPtQ r xv14 yv14]

/-- Opposite-chain vertices of variable gadget `(r, k)` (`9` vertices: `xv1, pI, xv3, xv4, pH,
xv4+2η, xv7, pG, xv7+2η`). -/
@[expose] def gadgetOppQ (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) : List (ℚ × ℚ) :=
  let v := redVarAt n r k
  let P := redPOf n r
  let H := redH n
  let alpha := redAlpha n
  let deltaH := redDeltaH n
  let eta := redEta n
  let nQ : ℚ := (n : ℚ)
  let nkQ : ℚ := ((n - k : ℕ) : ℚ)
  let bx := P + redXOf n (n - 1 - k) - 600 * nQ
  let by0 := -H + alpha * nkQ * nkQ
  let dT := if redLitInClause ψ r v true then alpha * nkQ / 2 else 0
  let yT := by0 + dT
  let yF := by0
  let xv1 := bx + 1
  let yv1 := by0 + 6000 * nQ * nQ
  let sI := (yv1 - yT) / (xv1 - bx)
  let xv11 := bx + 600 * nQ - 1
  let yv11 := by0 - 500 * nQ
  let xF := bx + 600 * nQ
  let xv3 := bx + 200 * nQ
  let sV3 := (yv1 - yF) / (xF - xv1)
  let yv3 := yv1 - sV3 * (xv3 - xv1)
  let sH := 500 * nQ + deltaH
  let xv4 := bx + 607 * nQ
  let yv4 := yv11 + sH * (xv4 - xv11)
  let xv7 := bx + 900 * nQ
  let yv7 := by0 + 3400 * nQ * nQ
  let sG := (yv7 - yT) / (xv7 - bx)
  [redPtQ r xv1 yv1,
   redPtQ r (xv1 + eta) (yv1 + sI * eta),
   redPtQ r xv3 yv3,
   redPtQ r xv4 yv4,
   redPtQ r (xv4 + eta) (yv4 + sH * eta),
   redPtQ r (xv4 + 2 * eta) yv4,
   redPtQ r xv7 yv7,
   redPtQ r (xv7 + eta) (yv7 + sG * eta),
   redPtQ r (xv7 + 2 * eta) yv7]

/-- Clause target vertex `c₃` on the main chain of round `r`. -/
@[expose] def clauseMainQ (n r : ℕ) : ℚ × ℚ :=
  let P := redPOf n r
  let xC3 := P + redXOf n (n - 1) - 600 * (n : ℚ) + (n : ℚ) * redW n
  redPtQ r xC3 (-redH n)

/-- Main-chain vertices of round `r`. -/
@[expose] def roundMainQ (n : ℕ) (ψ : CNF ℕ) (r : ℕ) : List (ℚ × ℚ) :=
  anchorMainQ n r ++ (List.range n).flatMap (gadgetMainQ n ψ r) ++ [clauseMainQ n r]

/-- Opposite-chain vertices of round `r`. -/
@[expose] def roundOppQ (n : ℕ) (ψ : CNF ℕ) (r : ℕ) : List (ℚ × ℚ) :=
  anchorOppQ n r ++ (List.range n).flatMap (gadgetOppQ n ψ r)

/-- Floor vertices contributed by round `r`. -/
@[expose] def roundFloorQ (n : ℕ) (ψ : CNF ℕ) (r : ℕ) : List (ℚ × ℚ) :=
  if r % 2 = 0 then roundMainQ n ψ r else roundOppQ n ψ r

/-- Ceiling vertices contributed by round `r`. -/
@[expose] def roundCeilQ (n : ℕ) (ψ : CNF ℕ) (r : ℕ) : List (ℚ × ℚ) :=
  if r % 2 = 0 then roundOppQ n ψ r else roundMainQ n ψ r

/-- Rightmost polygon endpoint for `n` variables and `m` clauses (`m ≥ 1`). -/
@[expose] def redRightPtQ (n m : ℕ) : ℚ × ℚ :=
  let lastR := m - 1
  let xC3Last := redPOf n lastR + redXOf n (n - 1) - 600 * (n : ℚ) + (n : ℚ) * redW n
  let xR := xC3Last + 1000
  let yR := if lastR % 2 = 0 then -redH n else redH n
  (xR, yR)

/-- Full rational floor chain of the reduction polygon. -/
@[expose] def redFloorQ (n : ℕ) (ψ : CNF ℕ) : List (ℚ × ℚ) :=
  [redLeftPtQ n] ++
  (List.range n).flatMap (startFloorQ n) ++
  (List.range ψ.length).flatMap (roundFloorQ n ψ) ++
  [redRightPtQ n ψ.length]

/-- Full rational ceiling chain of the reduction polygon. -/
@[expose] def redCeilQ (n : ℕ) (ψ : CNF ℕ) : List (ℚ × ℚ) :=
  [redLeftPtQ n] ++
  (List.range n).flatMap (startCeilQ n) ++
  (List.range ψ.length).flatMap (roundCeilQ n ψ) ++
  [redRightPtQ n ψ.length]

/-- Cyclic rational vertex list of the reduction polygon (floor left-to-right, then interior
ceiling vertices right-to-left). -/
@[expose] def redVertsQ (n : ℕ) (ψ : CNF ℕ) : List (ℚ × ℚ) :=
  let cl := redCeilQ n ψ
  let clInt := (cl.drop 1).take ((cl.drop 1).length - 1)
  redFloorQ n ψ ++ clInt.reverse

/-- Exact guard budget `K = n * (1 + 2 * m) + m + 1`. -/
@[expose] def redBudget (n m : ℕ) : ℕ :=
  n * (1 + 2 * m) + m + 1

/-- Complete many-one reduction `ThreeSAT → MonotoneHalfGuardProblem`. -/
@[expose] def reduceThreeSAT (φ : CNF ℕ) : List (ℚ × ℚ) × ℕ :=
  if !(φ.all fun c ↦ decide (c.length ≤ 3)) || φ.any List.isEmpty then
    noInstanceQ
  else if φ.isEmpty then
    yesInstanceQ
  else
    let ψ := (CNF.compact φ).relabel (· + 1)
    let n := (CNF.vars φ).length + 2
    (redVertsQ n ψ, redBudget n ψ.length)

/-! ### Characterization Equations for Reduction Coordinates -/

theorem redW_eq (n : ℕ) : redW n = 2000 * (n : ℚ) := rfl
theorem redX0_eq (n : ℕ) : redX0 n = 20000 * (n : ℚ) * (n : ℚ) := rfl
theorem redAlpha_eq (n : ℕ) : redAlpha n = 1 / (100 * (n : ℚ) * (n : ℚ)) := rfl
theorem redXOf_eq (n k : ℕ) : redXOf n k = redX0 n - (k : ℚ) * redW n := rfl
theorem redPOf_eq (n r : ℕ) : redPOf n r = (r : ℚ) * redSPin n := rfl
theorem redVarAt_eq (n r k : ℕ) : redVarAt n r k = if r % 2 = 0 then n - 1 - k else k := rfl
theorem redLitInClause_eq (ψ : CNF ℕ) (r v : ℕ) (isPos : Bool) :
    redLitInClause ψ r v isPos = (ψ.getD r []).any (fun l ↦ (l.1 == v) && (l.2 == isPos)) := rfl
theorem redPtQ_eq (r : ℕ) (x yl : ℚ) :
    redPtQ r x yl = (x, if r % 2 = 0 then yl else -yl) := rfl
theorem redLeftPtQ_eq (n : ℕ) : redLeftPtQ n = (-redX0 n - 1000, -redH n) := rfl
theorem startCeilQ_eq (n k : ℕ) :
    startCeilQ n k =
      let Xk := redXOf n k; let xk := -Xk; let H := redH n; let eta := redEta n
      let hF := H * Xk / (Xk - 600 * (n : ℚ))
      [(xk, hF), (xk + eta, hF + 50 * H * eta), (xk + 2 * eta, hF)] := rfl
theorem startFloorQ_eq (n k : ℕ) :
    startFloorQ n k =
      let xk := -redXOf n k; let H := redH n; let eta := redEta n; let slopeB := 2 * H / 100
      [(xk + 100, -H), (xk + 100 + eta, -H - slopeB * eta), (xk + 100 + 2 * eta, -H)] := rfl
theorem anchorMainQ_eq (n r : ℕ) :
    anchorMainQ n r =
      let P := redPOf n r; let H := redH n; let eta := redEta n
      let yAnc := -H + 2 * redAlpha n * (n : ℚ) * (n : ℚ)
      [redPtQ r P yAnc, redPtQ r (P + eta) (yAnc - 50 * H * eta)] := rfl
theorem anchorOppQ_eq (n r : ℕ) :
    anchorOppQ n r =
      let P := redPOf n r; let H := redH n; let eta := redEta n; let nQ : ℚ := (n : ℚ)
      let yAnc := -H + 2 * redAlpha n * nQ * nQ
      let slopeAncOpp := (-60 * nQ - yAnc) / (100 * nQ)
      [redPtQ r P (30 * nQ), redPtQ r (P + 100 * nQ) (-60 * nQ),
       redPtQ r (P + 100 * nQ + eta) (-60 * nQ + slopeAncOpp * eta),
       redPtQ r (P + 100 * nQ + 2 * eta) (-60 * nQ)] := rfl
theorem gadgetSrcQ_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadgetSrcQ n ψ r k =
      let v := redVarAt n r k; let H := redH n; let alpha := redAlpha n; let nQ : ℚ := (n : ℚ)
      if r = 0 then let Xv := redXOf n v; ((-Xv, H), (-Xv, H * Xv / (Xv - 600 * nQ)))
      else
        let kp := n - 1 - k; let bxp := redPOf n (r - 1) + redXOf n (n - 1 - kp) - 600 * nQ
        let byp := -H + alpha * ((n - kp : ℕ) : ℚ) * ((n - kp : ℕ) : ℚ)
        let dTp := if redLitInClause ψ (r - 1) v true then
          alpha * ((n - kp : ℕ) : ℚ) / 2 else 0
        ((bxp, -(byp + dTp)), (bxp + 600 * nQ, -byp)) := rfl
theorem gadgetMainQ_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadgetMainQ n ψ r k =
      let v := redVarAt n r k; let P := redPOf n r; let H := redH n
      let alpha := redAlpha n; let eta := redEta n; let nQ : ℚ := (n : ℚ)
      let nkQ : ℚ := ((n - k : ℕ) : ℚ); let bx := P + redXOf n (n - 1 - k) - 600 * nQ
      let by0 := -H + alpha * nkQ * nkQ
      let dT := if redLitInClause ψ r v true then alpha * nkQ / 2 else 0
      let yT := by0 + dT; let yF := by0; let src := gadgetSrcQ n ψ r k
      let sD := (src.2.2 - yT) / (bx - src.2.1)
      let sF := (src.1.2 - yF) / (bx + 600 * nQ - src.1.1)
      let xv1 := bx + 1; let yv1 := by0 + 6000 * nQ * nQ
      let xv11 := bx + 600 * nQ - 1; let yv11 := by0 - 500 * nQ
      let sE := (yv1 - yv11) / (xv11 - xv1); let xF := bx + 600 * nQ; let xv14 := bx + 605 * nQ
      let yv14 := if redLitInClause ψ r v false then yF - alpha * nkQ / 100 else yF
      [redPtQ r bx yT, redPtQ r (bx + eta) (yT - sD * eta), redPtQ r xv11 yv11,
       redPtQ r (xv11 + eta) (yv11 - sE * eta), redPtQ r xF yF,
       redPtQ r (xF + eta) (yF - sF * eta), redPtQ r xv14 yv14] := rfl
theorem gadgetOppQ_eq (n : ℕ) (ψ : CNF ℕ) (r k : ℕ) :
    gadgetOppQ n ψ r k =
      let v := redVarAt n r k; let P := redPOf n r; let H := redH n
      let alpha := redAlpha n; let deltaH := redDeltaH n; let eta := redEta n
      let nQ : ℚ := (n : ℚ); let nkQ : ℚ := ((n - k : ℕ) : ℚ)
      let bx := P + redXOf n (n - 1 - k) - 600 * nQ; let by0 := -H + alpha * nkQ * nkQ
      let dT := if redLitInClause ψ r v true then alpha * nkQ / 2 else 0
      let yT := by0 + dT; let yF := by0; let xv1 := bx + 1; let yv1 := by0 + 6000 * nQ * nQ
      let sI := (yv1 - yT) / (xv1 - bx); let xv11 := bx + 600 * nQ - 1; let yv11 := by0 - 500 * nQ
      let xF := bx + 600 * nQ; let xv3 := bx + 200 * nQ
      let sV3 := (yv1 - yF) / (xF - xv1); let yv3 := yv1 - sV3 * (xv3 - xv1)
      let sH := 500 * nQ + deltaH; let xv4 := bx + 607 * nQ; let yv4 := yv11 + sH * (xv4 - xv11)
      let xv7 := bx + 900 * nQ; let yv7 := by0 + 3400 * nQ * nQ
      let sG := (yv7 - yT) / (xv7 - bx)
      [redPtQ r xv1 yv1, redPtQ r (xv1 + eta) (yv1 + sI * eta), redPtQ r xv3 yv3,
       redPtQ r xv4 yv4, redPtQ r (xv4 + eta) (yv4 + sH * eta), redPtQ r (xv4 + 2 * eta) yv4,
       redPtQ r xv7 yv7, redPtQ r (xv7 + eta) (yv7 + sG * eta), redPtQ r (xv7 + 2 * eta) yv7] := rfl
theorem clauseMainQ_eq (n r : ℕ) :
    clauseMainQ n r =
      redPtQ r (redPOf n r + redXOf n (n - 1) - 600 * (n : ℚ) + (n : ℚ) * redW n) (-redH n) := rfl
theorem roundMainQ_eq (n : ℕ) (ψ : CNF ℕ) (r : ℕ) :
    roundMainQ n ψ r =
      anchorMainQ n r ++ (List.range n).flatMap (gadgetMainQ n ψ r) ++ [clauseMainQ n r] := rfl
theorem roundOppQ_eq (n : ℕ) (ψ : CNF ℕ) (r : ℕ) :
    roundOppQ n ψ r = anchorOppQ n r ++ (List.range n).flatMap (gadgetOppQ n ψ r) := rfl
theorem roundFloorQ_eq (n : ℕ) (ψ : CNF ℕ) (r : ℕ) :
    roundFloorQ n ψ r = if r % 2 = 0 then roundMainQ n ψ r else roundOppQ n ψ r := rfl
theorem roundCeilQ_eq (n : ℕ) (ψ : CNF ℕ) (r : ℕ) :
    roundCeilQ n ψ r = if r % 2 = 0 then roundOppQ n ψ r else roundMainQ n ψ r := rfl
theorem redRightPtQ_eq (n m : ℕ) :
    redRightPtQ n m =
      let lastR := m - 1
      let xC3Last := redPOf n lastR + redXOf n (n - 1) - 600 * (n : ℚ) + (n : ℚ) * redW n
      (xC3Last + 1000, if lastR % 2 = 0 then -redH n else redH n) := rfl
theorem redFloorQ_eq (n : ℕ) (ψ : CNF ℕ) :
    redFloorQ n ψ = [redLeftPtQ n] ++ (List.range n).flatMap (startFloorQ n) ++
      (List.range ψ.length).flatMap (roundFloorQ n ψ) ++ [redRightPtQ n ψ.length] := rfl
theorem redCeilQ_eq (n : ℕ) (ψ : CNF ℕ) :
    redCeilQ n ψ = [redLeftPtQ n] ++ (List.range n).flatMap (startCeilQ n) ++
      (List.range ψ.length).flatMap (roundCeilQ n ψ) ++ [redRightPtQ n ψ.length] := rfl
theorem redVertsQ_eq (n : ℕ) (ψ : CNF ℕ) :
    redVertsQ n ψ =
      let cl := redCeilQ n ψ
      redFloorQ n ψ ++ ((cl.drop 1).take ((cl.drop 1).length - 1)).reverse := rfl
theorem redBudget_eq (n m : ℕ) : redBudget n m = n * (1 + 2 * m) + m + 1 := rfl
theorem reduceThreeSAT_eq (φ : CNF ℕ) :
    reduceThreeSAT φ =
      if !(φ.all fun c ↦ decide (c.length ≤ 3)) || φ.any List.isEmpty then noInstanceQ
      else if φ.isEmpty then yesInstanceQ
      else
        let ψ := (CNF.compact φ).relabel (· + 1)
        let n := (CNF.vars φ).length + 2
        (redVertsQ n ψ, redBudget n ψ.length) := rfl

/-! ### Polynomial-Time Computability of `reduceThreeSAT` -/

private abbrev encPtQ : (ℚ × ℚ) ↪ List Bool := encPair encRat encRat
private abbrev encRedCtx : (ℕ × CNF ℕ) ↪ List Bool := encPair encUnary (encCNFOver encUnary)
private abbrev encRoundCtx : (ℕ × CNF ℕ) × ℕ ↪ List Bool := encPair encRedCtx encUnary
private abbrev encGadgetCtx : ((ℕ × CNF ℕ) × ℕ) × ℕ ↪ List Bool := encPair encRoundCtx encUnary

private theorem poly_unary_to_rat {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ (f x : ℚ)) encIn encRat :=
  ComputableInPolyTime.rat_natCast.comp' (ComputableInPolyTime.unary_to_binary.comp' hf)

private theorem poly_const_rat {α : Type} {encIn : α ↪ List Bool} (q : ℚ) :
    ComputableInPolyTime (fun _ : α ↦ q) encIn encRat :=
  ComputableInPolyTime.const q

private theorem poly_isEven {α : Type} {encIn : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ decide (f x % 2 = 0)) encIn encBool := by
  have hmod : ComputableInPolyTime (fun x ↦ f x % 2) encIn encUnary :=
    ComputableInPolyTime.unary_mod' hf (ComputableInPolyTime.const 2)
  have hbeq : ComputableInPolyTime (fun x ↦ (f x % 2 == 0)) encIn encBool :=
    ComputableInPolyTime.unary_beq hmod (ComputableInPolyTime.const 0)
  have heq : (fun x ↦ decide (f x % 2 = 0)) = fun x ↦ (f x % 2 == 0) := by
    funext x; by_cases h : f x % 2 = 0 <;> simp [h]
  rw [heq]; exact hbeq

private theorem poly_ite_rat {α : Type} {encIn : α ↪ List Bool}
    {c : α → Bool} {f g : α → ℚ}
    (hc : ComputableInPolyTime c encIn encBool)
    (hf : ComputableInPolyTime f encIn encRat)
    (hg : ComputableInPolyTime g encIn encRat) :
    ComputableInPolyTime (fun x ↦ if c x = true then f x else g x) encIn encRat :=
  ComputableInPolyTime.ite' hc hf hg

private theorem poly_list_singleton {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x ↦ [f x]) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp' (hf.prod (ComputableInPolyTime.const []))

private theorem poly_list_cons {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encIn encB)
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun x ↦ f x :: g x) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp' (hf.prod hg)

private theorem poly_list_append {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β}
    (hf : ComputableInPolyTime f encIn (encList encB))
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun x ↦ f x ++ g x) encIn (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp' (hf.prod hg)

private theorem poly_redW {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redW (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_mul' (poly_const_rat 2000) (poly_unary_to_rat hn)

private theorem poly_redH {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redH (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' (poly_const_rat 20000) (poly_unary_to_rat hn))
    (poly_unary_to_rat hn)

private theorem poly_redX0 {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redX0 (fn x)) encIn encRat :=
  poly_redH hn

private theorem poly_redAlpha {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redAlpha (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_div' (poly_const_rat 1)
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (poly_const_rat 100) (poly_unary_to_rat hn))
      (poly_unary_to_rat hn))

private theorem poly_redDeltaH {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redDeltaH (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_div' (poly_redAlpha hn) (poly_const_rat 10000)

private theorem poly_redEta {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redEta (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_div' (poly_redAlpha hn)
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (poly_const_rat 100000000) (poly_unary_to_rat hn))
      (poly_unary_to_rat hn))

private theorem poly_redXOf {α : Type} {encIn : α ↪ List Bool} {fn fk : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hk : ComputableInPolyTime fk encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redXOf (fn x) (fk x)) encIn encRat :=
  ComputableInPolyTime.rat_sub' (poly_redX0 hn)
    (ComputableInPolyTime.rat_mul' (poly_unary_to_rat hk) (poly_redW hn))

private theorem poly_redSPin {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redSPin (fn x)) encIn encRat :=
  ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_add' (poly_redX0 hn)
      (poly_redXOf hn (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1))))
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) (poly_unary_to_rat hn))

private theorem poly_redPOf {α : Type} {encIn : α ↪ List Bool} {fn fr : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redPOf (fn x) (fr x)) encIn encRat :=
  ComputableInPolyTime.rat_mul' (poly_unary_to_rat hr) (poly_redSPin hn)

private theorem poly_redVarAt {α : Type} {encIn : α ↪ List Bool} {fn fr fk : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encUnary)
    (hk : ComputableInPolyTime fk encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redVarAt (fn x) (fr x) (fk x)) encIn encUnary := by
  have heq : (fun x ↦ redVarAt (fn x) (fr x) (fk x)) =
      fun x ↦ if decide (fr x % 2 = 0) = true then fn x - 1 - fk x else fk x := by
    funext x; simp [redVarAt]
  rw [heq]
  exact ComputableInPolyTime.ite' (poly_isEven hr)
    (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hk) hk

private theorem poly_redLitInClause {α : Type} {encIn : α ↪ List Bool}
    {fψ : α → CNF ℕ} {fr fv : α → ℕ} (isPos : Bool)
    (hψ : ComputableInPolyTime fψ encIn (encCNFOver encUnary))
    (hr : ComputableInPolyTime fr encIn encUnary)
    (hv : ComputableInPolyTime fv encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redLitInClause (fψ x) (fr x) (fv x) isPos) encIn encBool := by
  have hcl : ComputableInPolyTime (fun x ↦ (fψ x).getD (fr x) []) encIn
      (encList (encPair encUnary encBool)) :=
    ComputableInPolyTime.listGetDWithInput hψ hr []
  have htest : ComputableInPolyTime
      (fun p : α × (ℕ × Bool) ↦ (p.2.1 == fv p.1) && (p.2.2 == isPos))
      (encPair encIn (encPair encUnary encBool)) encBool := by
    have h1 : ComputableInPolyTime (fun p : α × (ℕ × Bool) ↦ p.2.1 == fv p.1)
        (encPair encIn (encPair encUnary encBool)) encBool :=
      ComputableInPolyTime.unary_beq
        (ComputableInPolyTime.fst' (ComputableInPolyTime.snd _ _))
        (hv.comp' (ComputableInPolyTime.fst _ _))
    have h2 : ComputableInPolyTime (fun p : α × (ℕ × Bool) ↦ p.2.2 == isPos)
        (encPair encIn (encPair encUnary encBool)) encBool := by
      cases isPos
      · have hnot : (fun p : α × (ℕ × Bool) ↦ (p.2.2 == false)) =
            fun p ↦ !p.2.2 := by funext p; cases p.2.2 <;> rfl
        rw [hnot]
        exact ComputableInPolyTime.bool_not.comp'
          (ComputableInPolyTime.snd' (ComputableInPolyTime.snd _ _))
      · have hid : (fun p : α × (ℕ × Bool) ↦ (p.2.2 == true)) = fun p ↦ p.2.2 := by
          funext p; cases p.2.2 <;> rfl
        rw [hid]
        exact ComputableInPolyTime.snd' (ComputableInPolyTime.snd _ _)
    exact ComputableInPolyTime.bool_and' h1 h2
  exact ComputableInPolyTime.anyWithInput hcl htest

private theorem poly_redPtQ {α : Type} {encIn : α ↪ List Bool}
    {fr : α → ℕ} {fx fyl : α → ℚ}
    (hr : ComputableInPolyTime fr encIn encUnary)
    (hx : ComputableInPolyTime fx encIn encRat)
    (hyl : ComputableInPolyTime fyl encIn encRat) :
    ComputableInPolyTime (fun x ↦ redPtQ (fr x) (fx x) (fyl x)) encIn encPtQ := by
  have hy : ComputableInPolyTime (fun x ↦ if decide (fr x % 2 = 0) = true then fyl x else -fyl x)
      encIn encRat :=
    poly_ite_rat (poly_isEven hr) hyl (ComputableInPolyTime.rat_neg' hyl)
  have heq : (fun x ↦ redPtQ (fr x) (fx x) (fyl x)) =
      fun x ↦ (fx x, if decide (fr x % 2 = 0) = true then fyl x else -fyl x) := by
    funext x; simp [redPtQ]
  rw [heq]
  exact hx.prod hy

private theorem poly_startCeilQ :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ startCeilQ p.1 p.2)
      (encPair encUnary encUnary) (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hXk := poly_redXOf hn hk
  have hxk := ComputableInPolyTime.rat_neg' hXk
  have hH := poly_redH hn
  have heta := poly_redEta hn
  have hnQ := poly_unary_to_rat hn
  have hhF := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' hH hXk)
    (ComputableInPolyTime.rat_sub' hXk (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ))
  have hp1 := hxk.prod hhF
  have hp2 := (ComputableInPolyTime.rat_add' hxk heta).prod
    (ComputableInPolyTime.rat_add' hhF
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' (poly_const_rat 50) hH) heta))
  have hp3 := (ComputableInPolyTime.rat_add' hxk
    (ComputableInPolyTime.rat_mul' (poly_const_rat 2) heta)).prod hhF
  exact poly_list_cons hp1 (poly_list_cons hp2 (poly_list_singleton hp3))

private theorem poly_startFloorQ :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ startFloorQ p.1 p.2)
      (encPair encUnary encUnary) (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.1) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.fst _ _
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p.2) (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hxk := ComputableInPolyTime.rat_neg' (poly_redXOf hn hk)
  have hH := poly_redH hn
  have hnH := ComputableInPolyTime.rat_neg' hH
  have heta := poly_redEta hn
  have hslopeB := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_mul' (poly_const_rat 2) hH) (poly_const_rat 100)
  have hx100 := ComputableInPolyTime.rat_add' hxk (poly_const_rat 100)
  have hp1 := hx100.prod hnH
  have hp2 := (ComputableInPolyTime.rat_add' hx100 heta).prod
    (ComputableInPolyTime.rat_sub' hnH (ComputableInPolyTime.rat_mul' hslopeB heta))
  have hp3 := (ComputableInPolyTime.rat_add' hx100
    (ComputableInPolyTime.rat_mul' (poly_const_rat 2) heta)).prod hnH
  exact poly_list_cons hp1 (poly_list_cons hp2 (poly_list_singleton hp3))

private theorem poly_yAncQ {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ -redH (fn x) + 2 * redAlpha (fn x) * (fn x : ℚ) * (fn x : ℚ))
      encIn encRat := by
  have hH := poly_redH hn
  have halpha := poly_redAlpha hn
  have hnQ := poly_unary_to_rat hn
  exact ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_neg' hH)
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' (poly_const_rat 2) halpha) hnQ) hnQ)

private theorem poly_anchorMainQ {α : Type} {encIn : α ↪ List Bool} {fn fr : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encUnary) :
    ComputableInPolyTime (fun x ↦ anchorMainQ (fn x) (fr x)) encIn (encList encPtQ) := by
  have hP := poly_redPOf hn hr
  have hH := poly_redH hn
  have heta := poly_redEta hn
  have hyAnc := poly_yAncQ hn
  have hp1 := poly_redPtQ hr hP hyAnc
  have hp2 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hP heta)
    (ComputableInPolyTime.rat_sub' hyAnc
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' (poly_const_rat 50) hH) heta))
  exact poly_list_cons hp1 (poly_list_singleton hp2)

private theorem poly_anchorOppQ {α : Type} {encIn : α ↪ List Bool} {fn fr : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hr : ComputableInPolyTime fr encIn encUnary) :
    ComputableInPolyTime (fun x ↦ anchorOppQ (fn x) (fr x)) encIn (encList encPtQ) := by
  have hP := poly_redPOf hn hr
  have hH := poly_redH hn
  have heta := poly_redEta hn
  have hnQ := poly_unary_to_rat hn
  have hyAnc := poly_yAncQ hn
  have hm60 := ComputableInPolyTime.rat_mul' (poly_const_rat (-60)) hnQ
  have h100 := ComputableInPolyTime.rat_mul' (poly_const_rat 100) hnQ
  have hslope := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_sub' hm60 hyAnc) h100
  have hp1 := poly_redPtQ hr hP (ComputableInPolyTime.rat_mul' (poly_const_rat 30) hnQ)
  have hp2 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hP h100) hm60
  have hp3 := poly_redPtQ hr
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' hP h100) heta)
    (ComputableInPolyTime.rat_add' hm60 (ComputableInPolyTime.rat_mul' hslope heta))
  have hp4 := poly_redPtQ hr
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' hP h100)
      (ComputableInPolyTime.rat_mul' (poly_const_rat 2) heta)) hm60
  exact poly_list_cons hp1 (poly_list_cons hp2 (poly_list_cons hp3 (poly_list_singleton hp4)))

private theorem poly_gctx_n :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ p.1.1.1) encGadgetCtx encUnary :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _))

private theorem poly_gctx_ψ :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ p.1.1.2) encGadgetCtx
      (encCNFOver encUnary) :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _))

private theorem poly_gctx_r :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ p.1.2) encGadgetCtx encUnary :=
  ComputableInPolyTime.snd' (ComputableInPolyTime.fst _ _)

private theorem poly_gctx_k :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ p.2) encGadgetCtx encUnary :=
  ComputableInPolyTime.snd _ _

private theorem poly_gadgetSrcQ :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ gadgetSrcQ p.1.1.1 p.1.1.2 p.1.2 p.2)
      encGadgetCtx (encPair encPtQ encPtQ) := by
  have hn := poly_gctx_n; have hψ := poly_gctx_ψ; have hr := poly_gctx_r; have hk := poly_gctx_k
  have hv := poly_redVarAt hn hr hk
  have hH := poly_redH hn
  have halpha := poly_redAlpha hn
  have hnQ := poly_unary_to_rat hn
  have hXv := poly_redXOf hn hv
  have hbr0 : ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦
      ((-redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2), redH p.1.1.1),
       (-redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2),
        redH p.1.1.1 * redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2) /
          (redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2) - 600 * (p.1.1.1 : ℚ)))))
      encGadgetCtx (encPair encPtQ encPtQ) :=
    ((ComputableInPolyTime.rat_neg' hXv).prod hH).prod
      ((ComputableInPolyTime.rat_neg' hXv).prod
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hH hXv)
          (ComputableInPolyTime.rat_sub' hXv
            (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ))))
  have hkp := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hk
  have hr1 := ComputableInPolyTime.unary_sub' hr (ComputableInPolyTime.const 1)
  have hnkp := ComputableInPolyTime.unary_sub' hn hkp
  have hnkpQ := poly_unary_to_rat hnkp
  have hbxp := ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_add' (poly_redPOf hn hr1)
      (poly_redXOf hn (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hkp)))
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)
  have hbyp := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_neg' hH)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' halpha hnkpQ) hnkpQ)
  have hdTp := poly_ite_rat (poly_redLitInClause true hψ hr1 hv)
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' halpha hnkpQ)
      (poly_const_rat 2))
    (poly_const_rat 0)
  have hbr1 : ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦
      let kp := p.1.1.1 - 1 - p.2
      let bxp := redPOf p.1.1.1 (p.1.2 - 1) + redXOf p.1.1.1 (p.1.1.1 - 1 - kp) -
        600 * (p.1.1.1 : ℚ)
      let byp := -redH p.1.1.1 + redAlpha p.1.1.1 * ((p.1.1.1 - kp : ℕ) : ℚ) *
        ((p.1.1.1 - kp : ℕ) : ℚ)
      let dTp := if redLitInClause p.1.1.2 (p.1.2 - 1) (redVarAt p.1.1.1 p.1.2 p.2) true = true
        then redAlpha p.1.1.1 * ((p.1.1.1 - kp : ℕ) : ℚ) / 2 else 0
      ((bxp, -(byp + dTp)), (bxp + 600 * (p.1.1.1 : ℚ), -byp)))
      encGadgetCtx (encPair encPtQ encPtQ) :=
    (hbxp.prod (ComputableInPolyTime.rat_neg' (ComputableInPolyTime.rat_add' hbyp hdTp))).prod
      ((ComputableInPolyTime.rat_add' hbxp
        (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)).prod
        (ComputableInPolyTime.rat_neg' hbyp))
  have hr0 : ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ decide (p.1.2 = 0))
      encGadgetCtx encBool := by
    have hbeq := ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0)
    have heq0 : (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ decide (p.1.2 = 0)) =
        fun p ↦ (p.1.2 == 0) := by
      funext p; by_cases h : p.1.2 = 0 <;> simp [h]
    rw [heq0]; exact hbeq
  have heq : (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ gadgetSrcQ p.1.1.1 p.1.1.2 p.1.2 p.2) =
      fun p ↦ if decide (p.1.2 = 0) = true then
        ((-redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2), redH p.1.1.1),
         (-redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2),
          redH p.1.1.1 * redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2) /
            (redXOf p.1.1.1 (redVarAt p.1.1.1 p.1.2 p.2) - 600 * (p.1.1.1 : ℚ))))
      else
        let kp := p.1.1.1 - 1 - p.2
        let bxp := redPOf p.1.1.1 (p.1.2 - 1) + redXOf p.1.1.1 (p.1.1.1 - 1 - kp) -
          600 * (p.1.1.1 : ℚ)
        let byp := -redH p.1.1.1 + redAlpha p.1.1.1 * ((p.1.1.1 - kp : ℕ) : ℚ) *
          ((p.1.1.1 - kp : ℕ) : ℚ)
        let dTp := if redLitInClause p.1.1.2 (p.1.2 - 1) (redVarAt p.1.1.1 p.1.2 p.2) true = true
          then redAlpha p.1.1.1 * ((p.1.1.1 - kp : ℕ) : ℚ) / 2 else 0
        ((bxp, -(byp + dTp)), (bxp + 600 * (p.1.1.1 : ℚ), -byp)) := by
    funext p; unfold gadgetSrcQ; simp only [decide_eq_true_eq]
  rw [heq]
  exact ComputableInPolyTime.ite' hr0 hbr0 hbr1

private theorem poly_gadgetMainQ :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ gadgetMainQ p.1.1.1 p.1.1.2 p.1.2 p.2)
      encGadgetCtx (encList encPtQ) := by
  have hn := poly_gctx_n; have hψ := poly_gctx_ψ; have hr := poly_gctx_r; have hk := poly_gctx_k
  have hv := poly_redVarAt hn hr hk
  have hP := poly_redPOf hn hr
  have hH := poly_redH hn
  have halpha := poly_redAlpha hn
  have heta := poly_redEta hn
  have hnQ := poly_unary_to_rat hn
  have hnkQ := poly_unary_to_rat (ComputableInPolyTime.unary_sub' hn hk)
  have hbx := ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_add' hP
      (poly_redXOf hn (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hk)))
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)
  have hby0 := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_neg' hH)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' halpha hnkQ) hnkQ)
  have hdT := poly_ite_rat (poly_redLitInClause true hψ hr hv)
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' halpha hnkQ) (poly_const_rat 2))
    (poly_const_rat 0)
  have hyT := ComputableInPolyTime.rat_add' hby0 hdT
  have hsrc := poly_gadgetSrcQ
  have hsxT := ComputableInPolyTime.fst' (ComputableInPolyTime.fst' hsrc)
  have hsyT := ComputableInPolyTime.snd' (ComputableInPolyTime.fst' hsrc)
  have hsxF := ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hsrc)
  have hsyF := ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hsrc)
  have hsD := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hsyF hyT) (ComputableInPolyTime.rat_sub' hbx hsxF)
  have hxF := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)
  have hsF := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hsyT hby0) (ComputableInPolyTime.rat_sub' hxF hsxT)
  have hxv1 := ComputableInPolyTime.rat_add' hbx (poly_const_rat 1)
  have hyv1 := ComputableInPolyTime.rat_add' hby0
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (poly_const_rat 6000) hnQ) hnQ)
  have hxv11 := ComputableInPolyTime.rat_sub' hxF (poly_const_rat 1)
  have hyv11 := ComputableInPolyTime.rat_sub' hby0
    (ComputableInPolyTime.rat_mul' (poly_const_rat 500) hnQ)
  have hsE := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hyv1 hyv11) (ComputableInPolyTime.rat_sub' hxv11 hxv1)
  have hxv14 := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 605) hnQ)
  have hyv14 := poly_ite_rat (poly_redLitInClause false hψ hr hv)
    (ComputableInPolyTime.rat_sub' hby0
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' halpha hnkQ)
        (poly_const_rat 100)))
    hby0
  have hp1 := poly_redPtQ hr hbx hyT
  have hp2 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hbx heta)
    (ComputableInPolyTime.rat_sub' hyT (ComputableInPolyTime.rat_mul' hsD heta))
  have hp3 := poly_redPtQ hr hxv11 hyv11
  have hp4 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv11 heta)
    (ComputableInPolyTime.rat_sub' hyv11 (ComputableInPolyTime.rat_mul' hsE heta))
  have hp5 := poly_redPtQ hr hxF hby0
  have hp6 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxF heta)
    (ComputableInPolyTime.rat_sub' hby0 (ComputableInPolyTime.rat_mul' hsF heta))
  have hp7 := poly_redPtQ hr hxv14 hyv14
  exact poly_list_cons hp1 (poly_list_cons hp2 (poly_list_cons hp3
    (poly_list_cons hp4 (poly_list_cons hp5 (poly_list_cons hp6 (poly_list_singleton hp7))))))

private theorem poly_gadgetOppQ :
    ComputableInPolyTime (fun p : ((ℕ × CNF ℕ) × ℕ) × ℕ ↦ gadgetOppQ p.1.1.1 p.1.1.2 p.1.2 p.2)
      encGadgetCtx (encList encPtQ) := by
  have hn := poly_gctx_n; have hψ := poly_gctx_ψ; have hr := poly_gctx_r; have hk := poly_gctx_k
  have hv := poly_redVarAt hn hr hk
  have hP := poly_redPOf hn hr
  have hH := poly_redH hn
  have halpha := poly_redAlpha hn
  have hdeltaH := poly_redDeltaH hn
  have heta := poly_redEta hn
  have hnQ := poly_unary_to_rat hn
  have hnkQ := poly_unary_to_rat (ComputableInPolyTime.unary_sub' hn hk)
  have hbx := ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_add' hP
      (poly_redXOf hn (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)) hk)))
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)
  have hby0 := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_neg' hH)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' halpha hnkQ) hnkQ)
  have hdT := poly_ite_rat (poly_redLitInClause true hψ hr hv)
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' halpha hnkQ) (poly_const_rat 2))
    (poly_const_rat 0)
  have hyT := ComputableInPolyTime.rat_add' hby0 hdT
  have hxv1 := ComputableInPolyTime.rat_add' hbx (poly_const_rat 1)
  have hyv1 := ComputableInPolyTime.rat_add' hby0
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (poly_const_rat 6000) hnQ) hnQ)
  have hsI := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hyv1 hyT) (ComputableInPolyTime.rat_sub' hxv1 hbx)
  have hxF := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ)
  have hxv11 := ComputableInPolyTime.rat_sub' hxF (poly_const_rat 1)
  have hyv11 := ComputableInPolyTime.rat_sub' hby0
    (ComputableInPolyTime.rat_mul' (poly_const_rat 500) hnQ)
  have hxv3 := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 200) hnQ)
  have hsV3 := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hyv1 hby0) (ComputableInPolyTime.rat_sub' hxF hxv1)
  have hyv3 := ComputableInPolyTime.rat_sub' hyv1
    (ComputableInPolyTime.rat_mul' hsV3 (ComputableInPolyTime.rat_sub' hxv3 hxv1))
  have hsH := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' (poly_const_rat 500) hnQ) hdeltaH
  have hxv4 := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 607) hnQ)
  have hyv4 := ComputableInPolyTime.rat_add' hyv11
    (ComputableInPolyTime.rat_mul' hsH (ComputableInPolyTime.rat_sub' hxv4 hxv11))
  have hxv7 := ComputableInPolyTime.rat_add' hbx
    (ComputableInPolyTime.rat_mul' (poly_const_rat 900) hnQ)
  have hyv7 := ComputableInPolyTime.rat_add' hby0
    (ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (poly_const_rat 3400) hnQ) hnQ)
  have hsG := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_sub' hyv7 hyT) (ComputableInPolyTime.rat_sub' hxv7 hbx)
  have h2eta := ComputableInPolyTime.rat_mul' (poly_const_rat 2) heta
  have hp1 := poly_redPtQ hr hxv1 hyv1
  have hp2 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv1 heta)
    (ComputableInPolyTime.rat_add' hyv1 (ComputableInPolyTime.rat_mul' hsI heta))
  have hp3 := poly_redPtQ hr hxv3 hyv3
  have hp4 := poly_redPtQ hr hxv4 hyv4
  have hp5 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv4 heta)
    (ComputableInPolyTime.rat_add' hyv4 (ComputableInPolyTime.rat_mul' hsH heta))
  have hp6 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv4 h2eta) hyv4
  have hp7 := poly_redPtQ hr hxv7 hyv7
  have hp8 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv7 heta)
    (ComputableInPolyTime.rat_add' hyv7 (ComputableInPolyTime.rat_mul' hsG heta))
  have hp9 := poly_redPtQ hr (ComputableInPolyTime.rat_add' hxv7 h2eta) hyv7
  exact poly_list_cons hp1 (poly_list_cons hp2 (poly_list_cons hp3
    (poly_list_cons hp4 (poly_list_cons hp5 (poly_list_cons hp6
      (poly_list_cons hp7 (poly_list_cons hp8 (poly_list_singleton hp9))))))))

private theorem poly_roundMainQ :
    ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundMainQ p.1.1 p.1.2 p.2)
      encRoundCtx (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ p.1.1) encRoundCtx encUnary :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ p.2) encRoundCtx encUnary :=
    ComputableInPolyTime.snd _ _
  have hanc := poly_anchorMainQ hn hr
  have hrange : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ List.range p.1.1)
      encRoundCtx (encList encUnary) :=
    ComputableInPolyTime.range.comp' hn
  have hgads : ComputableInPolyTime
      (fun p : (ℕ × CNF ℕ) × ℕ ↦ (List.range p.1.1).flatMap (gadgetMainQ p.1.1 p.1.2 p.2))
      encRoundCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWithInput hrange poly_gadgetMainQ
  have hcl : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ clauseMainQ p.1.1 p.2)
      encRoundCtx encPtQ := by
    have hnQ := poly_unary_to_rat hn
    have hxC3 := ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_add' (poly_redPOf hn hr)
          (poly_redXOf hn (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1))))
        (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ))
      (ComputableInPolyTime.rat_mul' hnQ (poly_redW hn))
    exact poly_redPtQ hr hxC3 (ComputableInPolyTime.rat_neg' (poly_redH hn))
  exact poly_list_append (poly_list_append hanc hgads) (poly_list_singleton hcl)

private theorem poly_roundOppQ :
    ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundOppQ p.1.1 p.1.2 p.2)
      encRoundCtx (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ p.1.1) encRoundCtx encUnary :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst _ _)
  have hr : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ p.2) encRoundCtx encUnary :=
    ComputableInPolyTime.snd _ _
  have hanc := poly_anchorOppQ hn hr
  have hrange : ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ List.range p.1.1)
      encRoundCtx (encList encUnary) :=
    ComputableInPolyTime.range.comp' hn
  have hgads : ComputableInPolyTime
      (fun p : (ℕ × CNF ℕ) × ℕ ↦ (List.range p.1.1).flatMap (gadgetOppQ p.1.1 p.1.2 p.2))
      encRoundCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWithInput hrange poly_gadgetOppQ
  exact poly_list_append hanc hgads

private theorem poly_roundFloorQ :
    ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundFloorQ p.1.1 p.1.2 p.2)
      encRoundCtx (encList encPtQ) := by
  have heq : (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundFloorQ p.1.1 p.1.2 p.2) =
      fun p ↦ if decide (p.2 % 2 = 0) = true then roundMainQ p.1.1 p.1.2 p.2
        else roundOppQ p.1.1 p.1.2 p.2 := by
    funext p; simp [roundFloorQ]
  rw [heq]
  exact ComputableInPolyTime.ite' (poly_isEven (ComputableInPolyTime.snd _ _))
    poly_roundMainQ poly_roundOppQ

private theorem poly_roundCeilQ :
    ComputableInPolyTime (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundCeilQ p.1.1 p.1.2 p.2)
      encRoundCtx (encList encPtQ) := by
  have heq : (fun p : (ℕ × CNF ℕ) × ℕ ↦ roundCeilQ p.1.1 p.1.2 p.2) =
      fun p ↦ if decide (p.2 % 2 = 0) = true then roundOppQ p.1.1 p.1.2 p.2
        else roundMainQ p.1.1 p.1.2 p.2 := by
    funext p; simp [roundCeilQ]
  rw [heq]
  exact ComputableInPolyTime.ite' (poly_isEven (ComputableInPolyTime.snd _ _))
    poly_roundOppQ poly_roundMainQ

private theorem poly_redLeftPtQ {α : Type} {encIn : α ↪ List Bool} {fn : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redLeftPtQ (fn x)) encIn encPtQ :=
  (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_neg' (poly_redX0 hn))
    (poly_const_rat 1000)).prod (ComputableInPolyTime.rat_neg' (poly_redH hn))

private theorem poly_redRightPtQ {α : Type} {encIn : α ↪ List Bool} {fn fm : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (hm : ComputableInPolyTime fm encIn encUnary) :
    ComputableInPolyTime (fun x ↦ redRightPtQ (fn x) (fm x)) encIn encPtQ := by
  have hlast := ComputableInPolyTime.unary_sub' hm (ComputableInPolyTime.const 1)
  have hnQ := poly_unary_to_rat hn
  have hxR := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_add' (poly_redPOf hn hlast)
          (poly_redXOf hn (ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1))))
        (ComputableInPolyTime.rat_mul' (poly_const_rat 600) hnQ))
      (ComputableInPolyTime.rat_mul' hnQ (poly_redW hn)))
    (poly_const_rat 1000)
  have hyR := poly_ite_rat (poly_isEven hlast)
    (ComputableInPolyTime.rat_neg' (poly_redH hn)) (poly_redH hn)
  have heq : (fun x ↦ redRightPtQ (fn x) (fm x)) =
      fun x ↦ (redPOf (fn x) (fm x - 1) + redXOf (fn x) (fn x - 1) - 600 * (fn x : ℚ) +
        (fn x : ℚ) * redW (fn x) + 1000,
        if decide ((fm x - 1) % 2 = 0) = true then -redH (fn x) else redH (fn x)) := by
    funext x; simp [redRightPtQ]
  rw [heq]
  exact hxR.prod hyR

private theorem poly_redFloorQ :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ redFloorQ p.1 p.2)
      encRedCtx (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.1) encRedCtx encUnary :=
    ComputableInPolyTime.fst _ _
  have hψ : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.2) encRedCtx (encCNFOver encUnary) :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.2.length) encRedCtx encUnary :=
    CNF.computableInPolyTime_length hψ
  have hstart : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ (List.range p.1).flatMap (startFloorQ p.1))
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWith poly_startFloorQ hn (ComputableInPolyTime.range.comp' hn)
  have hrounds : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ (List.range p.2.length).flatMap (roundFloorQ p.1 p.2))
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm) poly_roundFloorQ
  exact poly_list_append
    (poly_list_append (poly_list_append (poly_list_singleton (poly_redLeftPtQ hn)) hstart) hrounds)
    (poly_list_singleton (poly_redRightPtQ hn hm))

private theorem poly_redCeilQ :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ redCeilQ p.1 p.2)
      encRedCtx (encList encPtQ) := by
  have hn : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.1) encRedCtx encUnary :=
    ComputableInPolyTime.fst _ _
  have hψ : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.2) encRedCtx (encCNFOver encUnary) :=
    ComputableInPolyTime.snd _ _
  have hm : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ p.2.length) encRedCtx encUnary :=
    CNF.computableInPolyTime_length hψ
  have hstart : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ (List.range p.1).flatMap (startCeilQ p.1))
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWith poly_startCeilQ hn (ComputableInPolyTime.range.comp' hn)
  have hrounds : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ (List.range p.2.length).flatMap (roundCeilQ p.1 p.2))
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp' hm) poly_roundCeilQ
  exact poly_list_append
    (poly_list_append (poly_list_append (poly_list_singleton (poly_redLeftPtQ hn)) hstart) hrounds)
    (poly_list_singleton (poly_redRightPtQ hn hm))

private theorem poly_redVertsQ :
    ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ redVertsQ p.1 p.2)
      encRedCtx (encList encPtQ) := by
  have hclDrop : ComputableInPolyTime (fun p : ℕ × CNF ℕ ↦ (redCeilQ p.1 p.2).drop 1)
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.listDropWithInput poly_redCeilQ (ComputableInPolyTime.const 1)
  have hclIntLen : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦ ((redCeilQ p.1 p.2).drop 1).length - 1) encRedCtx encUnary :=
    ComputableInPolyTime.unary_sub'
      ((ComputableInPolyTime.length_list encPtQ).comp' hclDrop)
      (ComputableInPolyTime.const 1)
  have hclInt : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        ((redCeilQ p.1 p.2).drop 1).take (((redCeilQ p.1 p.2).drop 1).length - 1))
      encRedCtx (encList encPtQ) :=
    ComputableInPolyTime.listTakeWithInput hclDrop hclIntLen
  have hrev : ComputableInPolyTime
      (fun p : ℕ × CNF ℕ ↦
        (((redCeilQ p.1 p.2).drop 1).take (((redCeilQ p.1 p.2).drop 1).length - 1)).reverse)
      encRedCtx (encList encPtQ) :=
    (ComputableInPolyTime.listReverse encPtQ).comp' hclInt
  exact poly_list_append poly_redFloorQ hrev

private theorem poly_width3 :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.all fun c ↦ decide (c.length ≤ 3)) encCNF encBool := by
  have htest : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ decide (p.2.length ≤ 3))
      (encPair encCNF (encClause encNat)) encBool := by
    have hlen : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.length)
        (encPair encCNF (encClause encNat)) encUnary :=
      Clause.computableInPolyTime_length (ComputableInPolyTime.snd _ _)
    have hsub : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.length - 3)
        (encPair encCNF (encClause encNat)) encUnary :=
      ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 3)
    have hbeq : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ ↦ p.2.length - 3 == 0)
        (encPair encCNF (encClause encNat)) encBool :=
      ComputableInPolyTime.unary_beq hsub (ComputableInPolyTime.const 0)
    have heq : (fun p : CNF ℕ × Clause ℕ ↦ decide (p.2.length ≤ 3)) =
        fun p ↦ p.2.length - 3 == 0 := by
      funext p
      by_cases h : p.2.length ≤ 3
      · have h0 : p.2.length - 3 = 0 := Nat.sub_eq_zero_of_le h
        simp [h, h0]
      · have hne : p.2.length - 3 ≠ 0 := by omega
        simp [h, hne]
    rw [heq]; exact hbeq
  exact ComputableInPolyTime.allWithInput ComputableInPolyTime.id' htest

private theorem poly_badCNF :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ !(φ.all fun c ↦ decide (c.length ≤ 3)) || φ.any List.isEmpty)
      encCNF encBool := by
  have hempClause : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.any List.isEmpty) encCNF encBool :=
    ComputableInPolyTime.anyWithInput ComputableInPolyTime.id'
      ((ComputableInPolyTime.listIsEmpty' (encPair encNat encBool)).comp'
        (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp' poly_width3) hempClause

private theorem poly_shiftedCompact :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ (CNF.compact φ).relabel (· + 1))
      encCNF (encCNFOver encUnary) :=
  (CNF.computableInPolyTime_relabel
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
      (ComputableInPolyTime.const 1))).comp' (CNF.isPolyTime_compact encNat)

private theorem poly_redBudget_cnf :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ redBudget ((CNF.vars φ).length + 2)
        ((CNF.compact φ).relabel (· + 1)).length)
      encCNF encNat := by
  have hn : ComputableInPolyTime (fun φ : CNF ℕ ↦ (CNF.vars φ).length + 2) encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (CNF.computableInPolyTime_vars_length ComputableInPolyTime.id')
      (ComputableInPolyTime.const 2)
  have hm : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ((CNF.compact φ).relabel (· + 1)).length) encCNF encUnary :=
    CNF.computableInPolyTime_length poly_shiftedCompact
  have hbu : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ redBudget ((CNF.vars φ).length + 2)
        ((CNF.compact φ).relabel (· + 1)).length)
      encCNF encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' hn
          (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1)
            (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm)))
        hm)
      (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.unary_to_binary.comp' hbu

private theorem poly_redMain_cnf :
    ComputableInPolyTime
      (fun φ : CNF ℕ ↦ (redVertsQ ((CNF.vars φ).length + 2) ((CNF.compact φ).relabel (· + 1)),
        redBudget ((CNF.vars φ).length + 2) ((CNF.compact φ).relabel (· + 1)).length))
      encCNF encMonotoneHalfGuardInstance := by
  have hctx : ComputableInPolyTime
      (fun φ : CNF ℕ ↦ ((CNF.vars φ).length + 2, (CNF.compact φ).relabel (· + 1)))
      encCNF encRedCtx :=
    (ComputableInPolyTime.unary_add'
      (CNF.computableInPolyTime_vars_length (V := ℕ) ComputableInPolyTime.id')
      (ComputableInPolyTime.const 2)).prod poly_shiftedCompact
  exact (poly_redVertsQ.comp' hctx).prod poly_redBudget_cnf

/-- `reduceThreeSAT` is computable in polynomial time under `encCNF` and
`encMonotoneHalfGuardInstance`. -/
theorem computableInPolyTime_reduceThreeSAT :
    ComputableInPolyTime reduceThreeSAT encCNF encMonotoneHalfGuardInstance := by
  have hemp : ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.isEmpty) encCNF encBool :=
    ComputableInPolyTime.listIsEmpty' (encClause encNat)
  have hite := ComputableInPolyTime.ite' poly_badCNF (ComputableInPolyTime.const noInstanceQ)
    (ComputableInPolyTime.ite' hemp (ComputableInPolyTime.const yesInstanceQ) poly_redMain_cnf)
  have heq : reduceThreeSAT = fun φ ↦
      if (!(φ.all fun c ↦ decide (c.length ≤ 3)) || φ.any List.isEmpty) = true then noInstanceQ
      else if φ.isEmpty = true then yesInstanceQ
      else (redVertsQ ((CNF.vars φ).length + 2) ((CNF.compact φ).relabel (· + 1)),
        redBudget ((CNF.vars φ).length + 2) ((CNF.compact φ).relabel (· + 1)).length) := by
    funext φ; unfold reduceThreeSAT; rfl
  rw [heq]; exact hite

end Papers.arxiv_2204_13143
