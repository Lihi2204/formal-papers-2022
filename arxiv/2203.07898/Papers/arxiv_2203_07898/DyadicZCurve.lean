module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Sándor Kisfaludi-Bak,
   Marvin Künnemann, Dániel Marx, André Nusser, "Dynamic Time Warping Under Translation:
   Approximation Guided by Space-Filling Curves", arXiv:2203.07898,
   https://arxiv.org/abs/2203.07898. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.Morton
public import Papers.arxiv_2203_07898.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dyadic Cells, Space-Filling Z-Curve, and DFS Shell Partition

This module formalizes the recursive dyadic cell decomposition, the `d`-dimensional space-filling
z-curve (`main.tex:276-299`) with an exact bit-for-bit bridge in `ℝ^2` to `CslibFrontier`'s
`Nat.Morton`, exact `O(d)` closest/furthest `L_p` distances to dyadic cells, and the recursive
z-order DFS shell partition (`main.tex:392-447`).

## Main definitions

* `Papers.arxiv_2203_07898.DyadicCell`, `Papers.arxiv_2203_07898.DyadicCell.points`:
  recursive `2^d`-tree cells `C_i^ℓ` and their space-filling z-curve traversal order.
* `Papers.arxiv_2203_07898.cellMinDist`, `Papers.arxiv_2203_07898.cellMaxDist`,
  `Papers.arxiv_2203_07898.cellShell`, `Papers.arxiv_2203_07898.shellWeight`:
  `O(d)`-time exact closest/furthest `L_p` distance queries from a grid point `q` to a cell.
* `Papers.arxiv_2203_07898.dfsPartition`, `Papers.arxiv_2203_07898.dfsNodes`,
  `Papers.arxiv_2203_07898.dfsUpdatesTimed`:
  explicit z-order DFS generating `(1 + ε)`-approximate distance-shell cells.

## Main results

* `Papers.arxiv_2203_07898.DyadicCell.zCurve_eq_morton_two`:
  in `ℝ^2`, the z-curve agrees identically with `Nat.Morton.column` and `Nat.Morton.row`.
* `Papers.arxiv_2203_07898.dfsPartition_approx`:
  every cell in the DFS partition maintains a `(1 + ε)`-approximation to `‖p - τ‖_p`.
* `Papers.arxiv_2203_07898.dfsNodes_le_two_mul_length`:
  every `2^d`-ary DFS tree (`d ≥ 1`) visits at most `2 * |leaves| - 1` nodes.
-/

public section

namespace Papers.arxiv_2203_07898

open Cslib.Algorithms.Lean (TimeM)
open scoped ENNReal

/-! ### Helper for indexing into uniform-block flattened lists -/

/-- Indexing into the flattening of a list of uniform-length blocks. -/
theorem flatten_getElem_of_uniform_length {α : Type*} (L : List (List α)) (m : ℕ)
    (hL : ∀ l ∈ L, l.length = m) (a b : ℕ) (ha : a < L.length) (hb : b < m) :
    (L.flatten)[a * m + b]'(by
      have hlen : L.flatten.length = L.length * m := by
        rw [List.length_flatten]
        have hmap : L.map List.length = List.replicate L.length m := by
          refine List.ext_getElem (by simp) fun i hi _ => ?_
          simp only [List.getElem_map, List.getElem_replicate]
          exact hL _ (List.getElem_mem _)
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [hlen]
      calc a * m + b < a * m + m := by omega
        _ = (a + 1) * m := by ring
        _ ≤ L.length * m := Nat.mul_le_mul_right m (by omega)) =
    (L[a]'ha)[b]'(by rw [hL _ (List.getElem_mem _)]; exact hb) := by
  induction L generalizing a with
  | nil => simp at ha
  | cons hd tl ihL =>
    have hhd : hd.length = m := hL hd (List.mem_cons_self ..)
    cases a with
    | zero =>
      simp only [List.flatten_cons, zero_mul, zero_add]
      rw [List.getElem_append_left (by omega)]
      rfl
    | succ a' =>
      simp only [List.flatten_cons]
      have hge : hd.length ≤ (a' + 1) * m + b := by rw [hhd]; nlinarith
      rw [List.getElem_append_right hge]
      have hsub : (a' + 1) * m + b - hd.length = a' * m + b := by rw [hhd]; ring_nf; omega
      simp only [hsub]
      exact ihL (fun l hl => hL l (List.mem_cons_of_mem _ hl)) a' (by simpa using ha)

/-! ### Recursive dyadic cells and the `d`-dimensional z-curve (`main.tex:277-299`) -/

/-- A dyadic cell `C_c^ℓ` of side `2^ℓ` grid points at integer cell coordinates `c : Fin d → ℕ`. -/
@[ext]
structure DyadicCell (d : ℕ) where
  /-- Recursion level `ℓ` (cell has `2^ℓ` grid points per axis). -/
  level : ℕ
  /-- Cell index `c_k` along each coordinate axis `k`. -/
  coord : Fin d → ℕ

instance {d : ℕ} : DecidableEq (DyadicCell d) := fun a b =>
  decidable_of_iff (a.level = b.level ∧ ∀ k : Fin d, a.coord k = b.coord k)
    ⟨fun ⟨h1, h2⟩ => DyadicCell.ext h1 (funext h2),
      fun h => by subst h; exact ⟨rfl, fun _ => rfl⟩⟩

namespace DyadicCell

/-- Membership of an integer grid coordinate `x : Fin d → ℕ` in cell `c`. -/
@[expose] def contains {d : ℕ} (c : DyadicCell d) (x : Fin d → ℕ) : Prop :=
  ∀ k : Fin d, c.coord k * 2 ^ c.level ≤ x k ∧ x k < (c.coord k + 1) * 2 ^ c.level

/-- The `idx`-th child cell of `c` at level `c.level - 1`, for `idx ∈ Fin (2^d)`.
Bit `k` of `idx` selects the lower (`0`) or upper (`1`) half along axis `k`. -/
@[expose] def child {d : ℕ} (c : DyadicCell d) (idx : Fin (2 ^ d)) : DyadicCell d where
  level := c.level - 1
  coord := fun k => 2 * c.coord k + (idx.val / 2 ^ k.val) % 2

/-- Level projection of `DyadicCell.child`. -/
theorem child_level {d : ℕ} (c : DyadicCell d) (idx : Fin (2 ^ d)) :
    (c.child idx).level = c.level - 1 := rfl

/-- Coordinate projection of `DyadicCell.child`. -/
theorem child_coord {d : ℕ} (c : DyadicCell d) (idx : Fin (2 ^ d)) (k : Fin d) :
    (c.child idx).coord k = 2 * c.coord k + (idx.val / 2 ^ k.val) % 2 := rfl

/-- The list of all grid points in `c` ordered by the recursive space-filling z-curve. -/
def points {d : ℕ} : DyadicCell d → List (Fin d → ℕ)
  | ⟨0, coord⟩ => [coord]
  | ⟨ℓ + 1, coord⟩ =>
    (List.finRange (2 ^ d)).flatMap fun idx => ((DyadicCell.mk (ℓ + 1) coord).child idx).points
termination_by c => c.level
decreasing_by
  simp only [child]
  omega

theorem points_zero {d : ℕ} (coord : Fin d → ℕ) :
    (DyadicCell.mk 0 coord).points = [coord] := by
  rw [points]

theorem points_succ {d : ℕ} (ℓ : ℕ) (coord : Fin d → ℕ) :
    (DyadicCell.mk (ℓ + 1) coord).points =
      (List.finRange (2 ^ d)).flatMap fun idx =>
        ((DyadicCell.mk (ℓ + 1) coord).child idx).points := by
  rw [points]

/-- A level-`ℓ` cell contains exactly `(2^d)^ℓ` grid points. -/
theorem length_points {d : ℕ} (c : DyadicCell d) :
    c.points.length = (2 ^ d) ^ c.level := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero => simp [points_zero]
  | succ ℓ ih =>
    rw [points_succ, List.length_flatMap]
    have hmap : ((List.finRange (2 ^ d)).map fun idx =>
        ((DyadicCell.mk (ℓ + 1) coord).child idx).points.length) =
        List.replicate (2 ^ d) ((2 ^ d) ^ ℓ) := by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact ih _
    rw [hmap, List.sum_replicate, smul_eq_mul, pow_succ']

/-- `c.points` is nonempty. -/
theorem points_ne_nil {d : ℕ} (c : DyadicCell d) : c.points ≠ [] := by
  intro h
  have := c.length_points
  rw [h, List.length_nil] at this
  have hpos : 0 < (2 ^ d) ^ c.level := by positivity
  omega

/-- Every child of a level-`(ℓ + 1)` cell is contained in its parent. -/
theorem contains_of_child {d : ℕ} {ℓ : ℕ} {coord : Fin d → ℕ} {idx : Fin (2 ^ d)}
    {x : Fin d → ℕ} (hx : ((DyadicCell.mk (ℓ + 1) coord).child idx).contains x) :
    (DyadicCell.mk (ℓ + 1) coord).contains x := by
  intro k
  have hk := hx k
  simp only [child, Nat.add_sub_cancel] at hk
  have hbit : (idx.val / 2 ^ k.val) % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
  rw [pow_succ']
  constructor
  · calc
      coord k * (2 * 2 ^ ℓ) = (2 * coord k) * 2 ^ ℓ := by ring
      _ ≤ (2 * coord k + (idx.val / 2 ^ k.val) % 2) * 2 ^ ℓ :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      _ ≤ x k := hk.1
  · calc
      x k < (2 * coord k + (idx.val / 2 ^ k.val) % 2 + 1) * 2 ^ ℓ := hk.2
      _ ≤ (2 * coord k + 2) * 2 ^ ℓ := Nat.mul_le_mul_right _ (by omega)
      _ = (coord k + 1) * (2 * 2 ^ ℓ) := by ring

/-- Every point `x` in a level-`(ℓ + 1)` cell lies in a unique child `idx ∈ Fin (2^d)`. -/
theorem exists_unique_child_contains {d : ℕ} {ℓ : ℕ} {coord : Fin d → ℕ} {x : Fin d → ℕ}
    (hx : (DyadicCell.mk (ℓ + 1) coord).contains x) :
    ∃! idx : Fin (2 ^ d), ((DyadicCell.mk (ℓ + 1) coord).child idx).contains x := by
  let b : Fin d → ℕ := fun k => (x k / 2 ^ ℓ) % 2
  have hb_lt : ∀ k, b k < 2 := fun k => Nat.mod_lt _ (by decide)
  have hbit_eq : ∀ k : Fin d, x k / 2 ^ ℓ = 2 * coord k + b k := fun k => by
    have hk := hx k
    have hpow : 0 < 2 ^ ℓ := by positivity
    rw [pow_succ'] at hk
    have hlo : 2 * coord k ≤ x k / 2 ^ ℓ :=
      (Nat.le_div_iff_mul_le hpow).mpr (by linarith)
    have hhi : x k / 2 ^ ℓ < 2 * coord k + 2 :=
      (Nat.div_lt_iff_lt_mul hpow).mpr (by linarith)
    dsimp [b]; omega
  let idxVal : ℕ := ∑ k : Fin d, b k * 2 ^ k.val
  have hsum_lt : ∀ m (hm : m ≤ d),
      (∑ k : Fin m, b ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ * 2 ^ k.val) < 2 ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m' ih =>
      rw [Fin.sum_univ_castSucc, pow_succ']
      have h1 := ih (by omega)
      have h2 := hb_lt ⟨m', by omega⟩
      have h3 : b ⟨m', by omega⟩ * 2 ^ m' ≤ 2 ^ m' :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by omega : b ⟨m', by omega⟩ ≤ 1)) (by simp)
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have hidx_lt : idxVal < 2 ^ d := by
    simpa [idxVal] using hsum_lt d le_rfl
  have hdigit : ∀ (m : ℕ) (hm : m ≤ d) (j : ℕ) (hj : j < m),
      ((∑ k : Fin m, b ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ * 2 ^ k.val) / 2 ^ j) % 2 =
        b ⟨j, lt_of_lt_of_le hj hm⟩ := by
    intro m hm
    induction m with
    | zero => intro j hj; omega
    | succ m' ih =>
      intro j hj
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      set S := ∑ k : Fin m', b ⟨k.val, by omega⟩ * 2 ^ k.val
      have hS_lt : S < 2 ^ m' := hsum_lt m' (by omega)
      by_cases hjm : j < m'
      · have hdvd : 2 ^ (j + 1) ∣ 2 ^ m' := Nat.pow_dvd_pow 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        have hdiv : (S + b ⟨m', by omega⟩ * 2 ^ m') / 2 ^ j =
            S / 2 ^ j + 2 * (b ⟨m', by omega⟩ * q) := by
          have hpow : 0 < 2 ^ j := by positivity
          have heq : b ⟨m', by omega⟩ * 2 ^ m' = 2 ^ j * (2 * (b ⟨m', by omega⟩ * q)) := by
            rw [hq, pow_succ]; ring
          rw [heq, Nat.add_mul_div_left _ _ hpow]
        rw [hdiv, Nat.add_mul_mod_self_left]
        exact ih (by omega) j hjm
      · have hjeq : j = m' := by omega
        subst hjeq
        have hpow : 0 < 2 ^ j := by positivity
        rw [Nat.add_mul_div_right _ _ hpow, Nat.div_eq_of_lt hS_lt, zero_add,
          Nat.mod_eq_of_lt (hb_lt _)]
  refine ⟨⟨idxVal, hidx_lt⟩, ?_, ?_⟩
  · intro k
    simp only [child, Nat.add_sub_cancel]
    have hdk : (idxVal / 2 ^ k.val) % 2 = b k := by
      simpa [idxVal] using hdigit d le_rfl k.val k.isLt
    rw [hdk, ← hbit_eq k]
    have hpow : 0 < 2 ^ ℓ := by positivity
    exact ⟨Nat.div_mul_le_self (x k) (2 ^ ℓ), by
      have := Nat.lt_div_mul_add hpow (a := x k); linarith⟩
  · intro idx' hidx'
    have hbits_eq : ∀ k : Fin d, (idx'.val / 2 ^ k.val) % 2 = b k := fun k => by
      have hk := hidx' k
      simp only [child, Nat.add_sub_cancel] at hk
      have hpow : 0 < 2 ^ ℓ := by positivity
      have hq : x k / 2 ^ ℓ = 2 * coord k + (idx'.val / 2 ^ k.val) % 2 := by
        have h1 := (Nat.le_div_iff_mul_le hpow).mpr hk.1
        have h2 := (Nat.div_lt_iff_lt_mul hpow).mpr hk.2
        omega
      have := hbit_eq k
      omega
    have hrecon : ∀ (m : ℕ) (v : ℕ), v < 2 ^ m →
        v = ∑ k : Fin m, ((v / 2 ^ k.val) % 2) * 2 ^ k.val := by
      intro m
      induction m with
      | zero => intro v hv; simp; omega
      | succ m' ih =>
        intro v hv
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hlo : v % 2 ^ m' < 2 ^ m' := Nat.mod_lt _ (by positivity)
        have hhi : v / 2 ^ m' < 2 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hv)
        have hmod_bit : ∀ k : Fin m', ((v % 2 ^ m') / 2 ^ k.val) % 2 = (v / 2 ^ k.val) % 2 := by
          intro k
          have hdiv_eq : v = v % 2 ^ m' + 2 ^ m' * (v / 2 ^ m') := (Nat.mod_add_div v _).symm
          obtain ⟨q, hq⟩ := Nat.pow_dvd_pow 2 (show k.val + 1 ≤ m' by omega)
          have h1 : 2 ^ m' * (v / 2 ^ m') = 2 ^ k.val * (2 * (q * (v / 2 ^ m'))) := by
            rw [hq, pow_succ]; ring
          conv_rhs => rw [hdiv_eq, h1, Nat.add_mul_div_left _ _ (by positivity),
            Nat.add_mul_mod_self_left]
        have hsum_lo : ∑ k : Fin m', ((v / 2 ^ k.val) % 2) * 2 ^ k.val = v % 2 ^ m' := by
          conv_rhs => rw [ih (v % 2 ^ m') hlo]
          exact Finset.sum_congr rfl fun k _ => by rw [hmod_bit k]
        rw [hsum_lo, Nat.mod_eq_of_lt hhi]
        have := Nat.mod_add_div v (2 ^ m')
        linarith
    apply Fin.ext
    rw [hrecon d idx'.val idx'.isLt]
    dsimp [idxVal]
    exact Finset.sum_congr rfl fun k _ => by rw [hbits_eq k]

/-- `x ∈ c.points` if and only if `c.contains x`. -/
theorem mem_points_iff {d : ℕ} (c : DyadicCell d) (x : Fin d → ℕ) :
    x ∈ c.points ↔ c.contains x := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero =>
    simp only [points_zero, List.mem_singleton, contains, pow_zero, mul_one]
    constructor
    · rintro rfl k; omega
    · intro h; funext k; have := h k; omega
  | succ ℓ ih =>
    rw [points_succ, List.mem_flatMap]
    constructor
    · rintro ⟨idx, _, hmem⟩
      exact contains_of_child ((ih _).mp hmem)
    · intro hx
      obtain ⟨idx, hidx, _⟩ := exists_unique_child_contains hx
      exact ⟨idx, List.mem_finRange idx, (ih _).mpr hidx⟩

/-- All grid points in `c.points` are pairwise distinct. -/
theorem nodup_points {d : ℕ} (c : DyadicCell d) : c.points.Nodup := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero => simp [points_zero]
  | succ ℓ ih =>
    rw [points_succ, List.nodup_flatMap]
    refine ⟨fun idx _ => ih _, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (2 ^ d))
    intro a b _ _ hne x hxa hxb
    have ha := (mem_points_iff _ x).mp hxa
    have hb := (mem_points_iff _ x).mp hxb
    obtain ⟨_, _, huniq⟩ := exists_unique_child_contains (contains_of_child ha)
    exact hne ((huniq a ha).trans (huniq b hb).symm)

/-- In `ℝ^2`, the z-curve ordering of the root cell `⟨K, 0⟩` agrees bit-for-bit with
`CslibFrontier`'s `Nat.Morton` (`column` on axis `0`, `row` on axis `1`). -/
theorem zCurve_eq_morton_two (K : ℕ) (z : ℕ) (hz : z < 4 ^ K) :
    let root : DyadicCell 2 := ⟨K, fun _ => 0⟩
    root.points[z]'(by simpa [length_points] using hz) =
      fun k : Fin 2 => if k = 0 then Nat.Morton.column z else Nat.Morton.row z := by
  suffices h : ∀ (K : ℕ) (coord : Fin 2 → ℕ) (z : ℕ) (hz : z < 4 ^ K),
      (DyadicCell.mk K coord).points[z]'(by simpa [length_points] using hz) =
        fun k : Fin 2 => coord k * 2 ^ K +
          if k = 0 then Nat.Morton.column z else Nat.Morton.row z by
    simpa using h K (fun _ => 0) z hz
  intro K
  induction K with
  | zero =>
    intro coord z hz
    have hz0 : z = 0 := by omega
    subst hz0
    funext k
    simp only [pow_zero, mul_one, Nat.Morton.column_zero, Nat.Morton.row_zero, ite_self, add_zero]
    have hpt : (DyadicCell.mk 0 coord).points[0]'(by rw [points_zero]; simp) = coord := by
      simp [points_zero]
    exact congrFun hpt k
  | succ K ih =>
    intro coord z hz
    set t : ℕ := z / 4 ^ K
    set r : ℕ := z % 4 ^ K
    have ht : t < 4 := Nat.div_lt_of_lt_mul (by rwa [pow_succ] at hz)
    have hr : r < 4 ^ K := Nat.mod_lt z (by positivity)
    have hz_eq : z = t * 4 ^ K + r := by
      rw [mul_comm]
      exact (Nat.div_add_mod z (4 ^ K)).symm
    have hquad := Nat.Morton.row_column_quadrant ht hr
    rw [← hz_eq] at hquad
    let blocks : List (List (Fin 2 → ℕ)) :=
      (List.finRange 4).map fun idx => ((DyadicCell.mk (K + 1) coord).child idx).points
    have hblocks_len : ∀ l ∈ blocks, l.length = 4 ^ K := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨idx, _, rfl⟩
      simp [child, length_points]
    have hpts_eq : (DyadicCell.mk (K + 1) coord).points = blocks.flatten := by
      rw [points_succ]
      rfl
    have hget := flatten_getElem_of_uniform_length blocks (4 ^ K) hblocks_len t r
      (by simpa [blocks] using ht) hr
    have hidx_eq : (DyadicCell.mk (K + 1) coord).points[z]'(by simpa [length_points] using hz) =
        ((DyadicCell.mk (K + 1) coord).child ⟨t, ht⟩).points[r]'(by
          simpa [child, length_points] using hr) := by
      have h1 : (DyadicCell.mk (K + 1) coord).points[z]'(by simpa [length_points] using hz) =
          blocks.flatten[t * 4 ^ K + r]'(by
            have : blocks.flatten.length = 4 ^ (K + 1) := by
              rw [← hpts_eq, length_points]; norm_num
            rw [this, ← hz_eq]; exact hz) := by
        congr 1
      rw [h1, hget]
      simp [blocks]
    rw [hidx_eq]
    have ih_app := ih (((DyadicCell.mk (K + 1) coord).child ⟨t, ht⟩).coord) r hr
    change (DyadicCell.mk K (((DyadicCell.mk (K + 1) coord).child ⟨t, ht⟩).coord)).points[r]'(by
      simpa [length_points] using hr) = _
    rw [ih_app]
    funext k
    fin_cases k
    · simp only [Fin.zero_eta, ↓reduceIte, child, Fin.val_zero, pow_zero, Nat.div_one,
        hquad.2, pow_succ']
      ring
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h21 : 2 ^ (1 : Fin 2).val = 2 := by decide
      simp only [Fin.mk_one, h10, ↓reduceIte, child, h21, hquad.1]
      rw [pow_succ']
      have hmod2 : t / 2 % 2 = t / 2 := Nat.mod_eq_of_lt (by omega)
      rw [hmod2]
      ring

end DyadicCell

/-! ### Exact `O(d)` closest and furthest `L_p` distances to a dyadic cell -/

/-- Embed an integer grid coordinate `x : Fin d → ℕ` into `LpPoint d p` with origin and
spacing `R`. -/
@[expose] def gridPoint {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (origin : LpPoint d p)
    (x : Fin d → ℕ) : LpPoint d p :=
  WithLp.toLp p fun k => origin k + (x k : ℝ) * R

/-- Coordinate evaluation of `gridPoint`. -/
theorem gridPoint_apply {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (origin : LpPoint d p)
    (x : Fin d → ℕ) (k : Fin d) :
    gridPoint R origin x k = origin k + (x k : ℝ) * R := rfl

/-- Embed a signed integer grid coordinate `q : Fin d → ℤ` into `LpPoint d p`. -/
@[expose] def gridPointInt {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (origin : LpPoint d p)
    (q : Fin d → ℤ) : LpPoint d p :=
  WithLp.toLp p fun k => origin k + (q k : ℝ) * R

/-- Coordinate evaluation of `gridPointInt`. -/
theorem gridPointInt_apply {d : ℕ} {p : ℝ≥0∞} (R : ℝ) (origin : LpPoint d p)
    (q : Fin d → ℤ) (k : Fin d) :
    gridPointInt R origin q k = origin k + (q k : ℝ) * R := rfl

/-- Closest integer coordinate inside cell `c` to `q k` along axis `k`. -/
def cellMinCoord {d : ℕ} (c : DyadicCell d) (q : Fin d → ℤ) (k : Fin d) : ℕ :=
  let lo := c.coord k * 2 ^ c.level
  let hi := (c.coord k + 1) * 2 ^ c.level - 1
  if q k < (lo : ℤ) then lo
  else if (hi : ℤ) < q k then hi
  else (q k).toNat

/-- Furthest integer coordinate inside cell `c` from `q k` along axis `k`. -/
def cellMaxCoord {d : ℕ} (c : DyadicCell d) (q : Fin d → ℤ) (k : Fin d) : ℕ :=
  let lo := c.coord k * 2 ^ c.level
  let hi := (c.coord k + 1) * 2 ^ c.level - 1
  if |(hi : ℤ) - q k| ≤ |(lo : ℤ) - q k| then lo else hi

/-- Exact minimum `L_p` distance from grid point `q` to any point in cell `c` (computed in `O(d)`
arithmetic operations). -/
noncomputable def cellMinDist {d : ℕ} (p : ℝ≥0∞) (R : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) : ℝ :=
  R * ‖(WithLp.toLp p fun k : Fin d => (cellMinCoord c q k : ℝ) - (q k : ℝ) : LpPoint d p)‖

/-- Exact maximum `L_p` distance from grid point `q` to any point in cell `c` (computed in `O(d)`
arithmetic operations). -/
noncomputable def cellMaxDist {d : ℕ} (p : ℝ≥0∞) (R : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) : ℝ :=
  R * ‖(WithLp.toLp p fun k : Fin d => (cellMaxCoord c q k : ℝ) - (q k : ℝ) : LpPoint d p)‖

theorem cellMinCoord_contains {d : ℕ} (c : DyadicCell d) (q : Fin d → ℤ) :
    c.contains (cellMinCoord c q) := by
  intro k
  have hpow : 0 < 2 ^ c.level := by positivity
  have hadd : (c.coord k + 1) * 2 ^ c.level = c.coord k * 2 ^ c.level + 2 ^ c.level := by ring
  unfold cellMinCoord
  dsimp only
  split_ifs with h1 h2
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨by omega, by omega⟩
  · push Not at h1 h2
    have hnn : 0 ≤ q k := by omega
    have hto : ((q k).toNat : ℤ) = q k := Int.toNat_of_nonneg hnn
    omega

theorem cellMaxCoord_contains {d : ℕ} (c : DyadicCell d) (q : Fin d → ℤ) :
    c.contains (cellMaxCoord c q) := by
  intro k
  have hpow : 0 < 2 ^ c.level := by positivity
  have hadd : (c.coord k + 1) * 2 ^ c.level = c.coord k * 2 ^ c.level + 2 ^ c.level := by ring
  unfold cellMaxCoord
  dsimp only
  split_ifs
  · exact ⟨le_rfl, by omega⟩
  · exact ⟨by omega, by omega⟩

theorem norm_gridPoint_sub_gridPointInt {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) (origin : LpPoint d p) (x : Fin d → ℕ) (q : Fin d → ℤ) :
    ‖gridPoint R origin x - gridPointInt R origin q‖ =
      R * ‖(WithLp.toLp p fun k : Fin d => (x k : ℝ) - (q k : ℝ) : LpPoint d p)‖ := by
  have hsmul : gridPoint R origin x - gridPointInt R origin q =
      R • (WithLp.toLp p fun k : Fin d => (x k : ℝ) - (q k : ℝ) : LpPoint d p) := by
    ext k
    simp [gridPoint, gridPointInt]
    ring
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]

theorem cellMinDist_eq_norm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) (origin : LpPoint d p) (q : Fin d → ℤ) (c : DyadicCell d) :
    cellMinDist p R q c = ‖gridPoint R origin (cellMinCoord c q) - gridPointInt R origin q‖ := by
  rw [norm_gridPoint_sub_gridPointInt hR]
  rfl

theorem cellMaxDist_eq_norm {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) (origin : LpPoint d p) (q : Fin d → ℤ) (c : DyadicCell d) :
    cellMaxDist p R q c = ‖gridPoint R origin (cellMaxCoord c q) - gridPointInt R origin q‖ := by
  rw [norm_gridPoint_sub_gridPointInt hR]
  rfl

/-- `cellMinDist` and `cellMaxDist` bound the `L_p` distance from `q` to every point in `c`,
and are attained at `cellMinCoord` and `cellMaxCoord`. -/
theorem cellMinDist_le_and_le_cellMaxDist {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : ℝ} (hR : 0 ≤ R) (origin : LpPoint d p) (q : Fin d → ℤ) (c : DyadicCell d)
    {x : Fin d → ℕ} (hx : c.contains x) :
    cellMinDist p R q c ≤ ‖gridPoint R origin x - gridPointInt R origin q‖ ∧
      ‖gridPoint R origin x - gridPointInt R origin q‖ ≤ cellMaxDist p R q c := by
  rw [norm_gridPoint_sub_gridPointInt hR]
  constructor
  · unfold cellMinDist
    refine mul_le_mul_of_nonneg_left (norm_lp_le_of_forall_abs_le fun k => ?_) hR
    have hk := hx k
    have hpow : 0 < 2 ^ c.level := by positivity
    simp only [cellMinCoord]
    split_ifs with h1 h2
    · have hlo : ((c.coord k * 2 ^ c.level : ℕ) : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hk.1
      have hq : (q k : ℝ) < ((c.coord k * 2 ^ c.level : ℕ) : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have hhi : (x k : ℝ) ≤ (((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show x k ≤ (c.coord k + 1) * 2 ^ c.level - 1 by omega)
      have hq : (((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) < (q k : ℝ) := by
        exact_mod_cast h2
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · push Not at h1 h2
      have hnn : 0 ≤ q k := by omega
      have hto : ((q k).toNat : ℝ) = (q k : ℝ) := by
        have : ((q k).toNat : ℤ) = q k := Int.toNat_of_nonneg hnn
        exact_mod_cast this
      rw [hto, sub_self, abs_zero]
      exact abs_nonneg _
  · unfold cellMaxDist
    refine mul_le_mul_of_nonneg_left (norm_lp_le_of_forall_abs_le fun k => ?_) hR
    have hk := hx k
    have hpow : 0 < 2 ^ c.level := by positivity
    have hlo : ((c.coord k * 2 ^ c.level : ℕ) : ℝ) ≤ (x k : ℝ) := by exact_mod_cast hk.1
    have hhi : (x k : ℝ) ≤ (((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show x k ≤ (c.coord k + 1) * 2 ^ c.level - 1 by omega)
    have hmax : |(x k : ℝ) - (q k : ℝ)| ≤
        max |((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ)|
          |(((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ)| := by
      rw [abs_le]
      constructor
      · have := neg_abs_le (((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ))
        have := le_max_left |((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ)|
          |(((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ)|
        linarith
      · have := le_abs_self ((((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ))
        have := le_max_right |((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ)|
          |(((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ)|
        linarith
    simp only [cellMaxCoord]
    split_ifs with hcmp
    · have hcmpR : |(((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ)| ≤
          |((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ)| := by
        exact_mod_cast hcmp
      exact hmax.trans (max_le le_rfl hcmpR)
    · have hcmpR : |((c.coord k * 2 ^ c.level : ℕ) : ℝ) - (q k : ℝ)| ≤
          |(((c.coord k + 1) * 2 ^ c.level - 1 : ℕ) : ℝ) - (q k : ℝ)| := by
        exact_mod_cast (le_of_not_ge hcmp)
      exact hmax.trans (max_le hcmpR le_rfl)

/-! ### Stopping rule and recursive DFS partition (`main.tex:392-447`) -/

/-- Decidable `O(d)` test whether all points in cell `c` lie in some distance shell
`[(1 + ε)^(e - 1), (1 + ε)^(e + 1)]` from `q`; returns `some e` if so, `none` otherwise. -/
noncomputable def cellShell {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) : Option ℤ :=
  let dMin := cellMinDist p R q c
  let dMax := cellMaxDist p R q c
  if 0 < dMin then
    let e : ℤ := ⌊Real.log dMin / Real.log (1 + ε)⌋ + 1
    if dMax ≤ (1 + ε) ^ (e + 1) then some e else none
  else none

/-- The weight associated with a shell result `some e ↦ (1 + ε)^e`, `none ↦ 0`. -/
@[expose] noncomputable def shellWeight (ε : ℝ) : Option ℤ → ℝ
  | some e => (1 + ε) ^ e
  | none => 0

/-- `shellWeight` vanishes on `none`. -/
theorem shellWeight_none (ε : ℝ) : shellWeight ε none = 0 := rfl

/-- `shellWeight` evaluates to `(1 + ε)^e` on `some e`. -/
theorem shellWeight_some (ε : ℝ) (e : ℤ) : shellWeight ε (some e) = (1 + ε) ^ e := rfl

theorem shellWeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (s : Option ℤ) : 0 ≤ shellWeight ε s := by
  cases s with
  | none => exact le_rfl
  | some e => exact zpow_nonneg (by linarith) e

theorem cellShell_eq_some_iff {d : ℕ} {p : ℝ≥0∞} {R ε : ℝ} (hε : 0 < ε) (q : Fin d → ℤ)
    (c : DyadicCell d) :
    (cellShell p R ε q c).isSome ↔
      ∃ e : ℤ, (1 + ε) ^ (e - 1) ≤ cellMinDist p R q c ∧
        cellMaxDist p R q c ≤ (1 + ε) ^ (e + 1) := by
  have h1ε : 1 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hbase_pos : 0 < 1 + ε := by linarith
  have hzpow_le_iff : ∀ (y : ℝ) (hy : 0 < y) (k : ℤ),
      (1 + ε) ^ k ≤ y ↔ (k : ℝ) ≤ Real.log y / Real.log (1 + ε) := fun y hy k => by
    rw [le_div_iff₀ hlog_pos, ← Real.log_zpow (1 + ε) k]
    exact (Real.log_le_log_iff (zpow_pos hbase_pos k) hy).symm
  unfold cellShell
  dsimp only
  constructor
  · intro hsome
    split_ifs at hsome with hpos hle
    · refine ⟨⌊Real.log (cellMinDist p R q c) / Real.log (1 + ε)⌋ + 1, ?_, hle⟩
      rw [add_sub_cancel_right, hzpow_le_iff _ hpos]
      exact Int.floor_le _
    · simp at hsome
    · simp at hsome
  · rintro ⟨e, hlo, hhi⟩
    have hpos : 0 < cellMinDist p R q c := lt_of_lt_of_le (zpow_pos hbase_pos _) hlo
    rw [ite_eq_left hpos]
    have he_le : e - 1 ≤ ⌊Real.log (cellMinDist p R q c) / Real.log (1 + ε)⌋ :=
      Int.le_floor.mpr ((hzpow_le_iff _ hpos (e - 1)).mp hlo)
    have hpow_le : (1 + ε) ^ (e + 1) ≤
        (1 + ε) ^ ((⌊Real.log (cellMinDist p R q c) / Real.log (1 + ε)⌋ + 1) + 1) :=
      zpow_le_zpow_right₀ h1ε.le (by omega)
    rw [ite_eq_left (hhi.trans hpow_le)]
    rfl

theorem cellShell_spec {d : ℕ} {p : ℝ≥0∞} {R ε : ℝ} (hε : 0 < ε) (q : Fin d → ℤ)
    (c : DyadicCell d) {e : ℤ} (he : cellShell p R ε q c = some e) :
    (1 + ε) ^ (e - 1) ≤ cellMinDist p R q c ∧ cellMaxDist p R q c ≤ (1 + ε) ^ (e + 1) := by
  have h1ε : 1 < 1 + ε := by linarith
  have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos h1ε
  have hbase_pos : 0 < 1 + ε := by linarith
  unfold cellShell at he
  dsimp only at he
  split_ifs at he with hpos hle
  obtain rfl : ⌊Real.log (cellMinDist p R q c) / Real.log (1 + ε)⌋ + 1 = e :=
    Option.some.inj he
  refine ⟨?_, hle⟩
  rw [add_sub_cancel_right]
  have hf := Int.floor_le (Real.log (cellMinDist p R q c) / Real.log (1 + ε))
  rw [le_div_iff₀ hlog_pos, ← Real.log_zpow (1 + ε)] at hf
  exact (Real.log_le_log_iff (zpow_pos hbase_pos _) hpos).mp hf

/-- Recursive z-order DFS partitioning cell `c` into leaf cells with associated distance shells
(`main.tex:392-399, 434-447`). -/
noncomputable def dfsPartition {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) :
    DyadicCell d → List (DyadicCell d × Option ℤ)
  | ⟨0, coord⟩ => [(⟨0, coord⟩, cellShell p R ε q ⟨0, coord⟩)]
  | ⟨ℓ + 1, coord⟩ =>
    match cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some e => [(⟨ℓ + 1, coord⟩, some e)]
    | none => (List.finRange (2 ^ d)).flatMap fun idx =>
        dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)
termination_by c => c.level
decreasing_by
  simp only [DyadicCell.child]
  omega

theorem dfsPartition_zero {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (coord : Fin d → ℕ) :
    dfsPartition p R ε q ⟨0, coord⟩ = [(⟨0, coord⟩, cellShell p R ε q ⟨0, coord⟩)] := by
  rw [dfsPartition]

theorem dfsPartition_succ {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (ℓ : ℕ)
    (coord : Fin d → ℕ) :
    dfsPartition p R ε q ⟨ℓ + 1, coord⟩ =
      match cellShell p R ε q ⟨ℓ + 1, coord⟩ with
      | some e => [(⟨ℓ + 1, coord⟩, some e)]
      | none => (List.finRange (2 ^ d)).flatMap fun idx =>
          dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx) := by
  rw [dfsPartition]

/-- Exact number of recursive quadtree nodes visited by `dfsPartition`. -/
noncomputable def dfsNodes {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) :
    DyadicCell d → ℕ
  | ⟨0, _⟩ => 1
  | ⟨ℓ + 1, coord⟩ =>
    match cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some _ => 1
    | none => 1 + ((List.finRange (2 ^ d)).map fun idx =>
        dfsNodes p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum
termination_by c => c.level
decreasing_by
  simp only [DyadicCell.child]
  omega

theorem dfsNodes_zero {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (coord : Fin d → ℕ) :
    dfsNodes p R ε q ⟨0, coord⟩ = 1 := by
  rw [dfsNodes]

theorem dfsNodes_succ {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (ℓ : ℕ) (coord : Fin d → ℕ) :
    dfsNodes p R ε q ⟨ℓ + 1, coord⟩ =
      match cellShell p R ε q ⟨ℓ + 1, coord⟩ with
      | some _ => 1
      | none => 1 + ((List.finRange (2 ^ d)).map fun idx =>
          dfsNodes p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum := by
  rw [dfsNodes]

/-- Timed explicit DFS returning the sorted update list `(cell, shell)` together with
its exact recursion-node count (`lem:explicit_updates`, `main.tex:434-447`). -/
noncomputable def dfsUpdatesTimed {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) : TimeM ℕ (List (DyadicCell d × Option ℤ)) :=
  ⟨dfsPartition p R ε q c, dfsNodes p R ε q c⟩

theorem dfsUpdatesTimed_ret {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (c : DyadicCell d) :
    (dfsUpdatesTimed p R ε q c).ret = dfsPartition p R ε q c := by
  unfold dfsUpdatesTimed; rfl

theorem dfsUpdatesTimed_time {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ) (c : DyadicCell d) :
    (dfsUpdatesTimed p R ε q c).time = dfsNodes p R ε q c := by
  unfold dfsUpdatesTimed; rfl

/-- Flattening `dfsPartition` reproduces the exact z-curve point sequence of `c`
(`main.tex:399`). -/
theorem dfsPartition_flatMap_points {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) :
    (dfsPartition p R ε q c).flatMap (fun cw => cw.1.points) = c.points := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero =>
    rw [dfsPartition_zero]
    simp
  | succ ℓ ih =>
    rw [dfsPartition_succ]
    cases hsh : cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some e => simp
    | none =>
      simp only [List.flatMap_assoc]
      rw [DyadicCell.points_succ]
      congr 1
      funext idx
      exact ih _

/-- Every cell `(C, s)` in `dfsPartition` provides a `(1 + ε)`-approximation to
`‖gridPoint R origin x - gridPointInt R origin q‖` for all `x ∈ C.points`
(`main.tex:394-396`). -/
theorem dfsPartition_approx {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (origin : LpPoint d p) (q : Fin d → ℤ)
    (root : DyadicCell d) {cw : DyadicCell d × Option ℤ} (hcw : cw ∈ dfsPartition p R ε q root)
    {x : Fin d → ℕ} (hx : cw.1.contains x) :
    ‖gridPoint R origin x - gridPointInt R origin q‖ / (1 + ε) ≤ shellWeight ε cw.2 ∧
      shellWeight ε cw.2 ≤ (1 + ε) * ‖gridPoint R origin x - gridPointInt R origin q‖ := by
  have hbase : 0 < 1 + ε := by linarith
  rcases root with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero =>
    rw [dfsPartition_zero] at hcw
    obtain rfl : cw = (⟨0, coord⟩, cellShell p R ε q ⟨0, coord⟩) := List.mem_singleton.mp hcw
    cases hsh : cellShell p R ε q ⟨0, coord⟩ with
    | some e =>
      obtain ⟨hlo, hhi⟩ := cellShell_spec hε q ⟨0, coord⟩ hsh
      obtain ⟨hmin, hmax⟩ := cellMinDist_le_and_le_cellMaxDist hR.le origin q ⟨0, coord⟩ hx
      simp only [shellWeight]
      constructor
      · rw [div_le_iff₀ hbase]
        have he1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ e * (1 + ε) := zpow_add_one₀ hbase.ne' e
        linarith
      · have he1 : (1 + ε) ^ e = (1 + ε) * (1 + ε) ^ (e - 1) := by
          rw [mul_comm, ← zpow_add_one₀ hbase.ne', sub_add_cancel]
        rw [he1]
        exact mul_le_mul_of_nonneg_left (hlo.trans hmin) hbase.le
    | none =>
      have hd0 : cellMinDist p R q ⟨0, coord⟩ = 0 := by
        by_contra hne
        have hpos : 0 < cellMinDist p R q ⟨0, coord⟩ :=
          lt_of_le_of_ne (mul_nonneg hR.le (norm_nonneg _)) (Ne.symm hne)
        have heq_mm : cellMaxDist p R q ⟨0, coord⟩ = cellMinDist p R q ⟨0, coord⟩ := by
          unfold cellMaxDist cellMinDist
          congr 2; ext k
          have h1 := cellMinCoord_contains ⟨0, coord⟩ q k
          have h2 := cellMaxCoord_contains ⟨0, coord⟩ q k
          simp only [pow_zero, mul_one] at h1 h2
          simp [show cellMaxCoord ⟨0, coord⟩ q k = coord k by omega,
            show cellMinCoord ⟨0, coord⟩ q k = coord k by omega]
        have hsome : (cellShell p R ε q ⟨0, coord⟩).isSome := by
          rw [cellShell_eq_some_iff hε]
          let e : ℤ := ⌊Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε)⌋ + 1
          have hlog_pos : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
          refine ⟨e, ?_, ?_⟩
          · dsimp [e]
            rw [add_sub_cancel_right]
            have hf := Int.floor_le
              (Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε))
            rw [le_div_iff₀ hlog_pos, ← Real.log_zpow (1 + ε)] at hf
            exact (Real.log_le_log_iff (zpow_pos hbase _) hpos).mp hf
          · rw [heq_mm]
            dsimp [e]
            have hf := Int.lt_floor_add_one
              (Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε))
            rw [div_lt_iff₀ hlog_pos] at hf
            have hcast :
                ((⌊Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε)⌋ : ℝ) + 1) =
                ((⌊Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε)⌋ + 1 : ℤ) : ℝ) := by
              push_cast; rfl
            rw [hcast, ← Real.log_zpow (1 + ε)] at hf
            have hlt := (Real.log_lt_log_iff hpos (zpow_pos hbase _)).mp hf
            have hstep : (1 + ε) ^
                (⌊Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε)⌋ + 1) ≤
                (1 + ε) ^
                  (⌊Real.log (cellMinDist p R q ⟨0, coord⟩) / Real.log (1 + ε)⌋ + 1 + 1) :=
              zpow_le_zpow_right₀ (by linarith) (by omega)
            exact hlt.le.trans hstep
        simp [hsh] at hsome
      have hdist0 : ‖gridPoint R origin x - gridPointInt R origin q‖ = 0 := by
        have h1 := cellMinCoord_contains ⟨0, coord⟩ q
        have hmin_eq : cellMinCoord ⟨0, coord⟩ q = x := by
          funext k
          have h1k := h1 k
          have hxk := hx k
          simp only [pow_zero, mul_one] at h1k hxk
          omega
        rw [norm_gridPoint_sub_gridPointInt hR.le, ← hmin_eq]
        exact hd0
      simp [shellWeight, hdist0]
  | succ ℓ ih =>
    rw [dfsPartition_succ] at hcw
    cases hsh : cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some e =>
      rw [hsh] at hcw
      obtain rfl : cw = (⟨ℓ + 1, coord⟩, some e) := List.mem_singleton.mp hcw
      obtain ⟨hlo, hhi⟩ := cellShell_spec hε q ⟨ℓ + 1, coord⟩ hsh
      obtain ⟨hmin, hmax⟩ := cellMinDist_le_and_le_cellMaxDist hR.le origin q ⟨ℓ + 1, coord⟩ hx
      simp only [shellWeight]
      constructor
      · rw [div_le_iff₀ hbase]
        have he1 : (1 + ε) ^ (e + 1) = (1 + ε) ^ e * (1 + ε) := zpow_add_one₀ hbase.ne' e
        linarith
      · have he1 : (1 + ε) ^ e = (1 + ε) * (1 + ε) ^ (e - 1) := by
          rw [mul_comm, ← zpow_add_one₀ hbase.ne', sub_add_cancel]
        rw [he1]
        exact mul_le_mul_of_nonneg_left (hlo.trans hmin) hbase.le
    | none =>
      rw [hsh] at hcw
      rcases List.mem_flatMap.mp hcw with ⟨idx, _, hmem⟩
      exact ih _ hmem

/-- Every `dfsPartition` is nonempty. -/
theorem dfsPartition_length_pos {d : ℕ} (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) :
    0 < (dfsPartition p R ε q c).length := by
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero => rw [dfsPartition_zero]; simp
  | succ ℓ ih =>
    rw [dfsPartition_succ]
    cases cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some _ => simp
    | none =>
      rw [List.length_flatMap]
      have h0 : ⟨0, by positivity⟩ ∈ List.finRange (2 ^ d) := List.mem_finRange _
      have hle :
          (dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child ⟨0, by positivity⟩)).length ≤
          ((List.finRange (2 ^ d)).map fun idx =>
            (dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).length).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨_, h0, rfl⟩)
      exact lt_of_lt_of_le (ih _) hle

/-- Exact `2^d`-ary tree node bound: for `d ≥ 1`, `dfsNodes ≤ 2 * (dfsPartition).length - 1`
(`lem:explicit_updates`, `main.tex:442-446`). -/
theorem dfsNodes_le_two_mul_length {d : ℕ} (hd : 0 < d) (p : ℝ≥0∞) (R ε : ℝ) (q : Fin d → ℤ)
    (c : DyadicCell d) :
    dfsNodes p R ε q c + 1 ≤ 2 * (dfsPartition p R ε q c).length := by
  have h2d : 2 ≤ 2 ^ d := Nat.le_self_pow (by omega) 2
  rcases c with ⟨ℓ, coord⟩
  induction ℓ generalizing coord with
  | zero =>
    rw [dfsNodes_zero, dfsPartition_zero]; simp
  | succ ℓ ih =>
    rw [dfsNodes_succ, dfsPartition_succ]
    cases cellShell p R ε q ⟨ℓ + 1, coord⟩ with
    | some _ => simp
    | none =>
      dsimp only
      rw [List.length_flatMap]
      have hsum : ∀ (L : List (Fin (2 ^ d))),
          (L.map fun idx => dfsNodes p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum +
            L.length ≤
          2 * (L.map fun idx =>
            (dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).length).sum := by
        intro L
        induction L with
        | nil => simp
        | cons a t ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have ha : dfsNodes p R ε q ((DyadicCell.mk (ℓ + 1) coord).child a) + 1 ≤
              2 * (dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child a)).length :=
            ih ((DyadicCell.mk (ℓ + 1) coord).child a).coord
          omega
      have hfin := hsum (List.finRange (2 ^ d))
      rw [List.length_finRange] at hfin
      change (1 + ((List.finRange (2 ^ d)).map fun idx =>
        dfsNodes p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).sum) + 1 ≤
        2 * ((List.finRange (2 ^ d)).map fun idx =>
          (dfsPartition p R ε q ((DyadicCell.mk (ℓ + 1) coord).child idx)).length).sum
      omega

end Papers.arxiv_2203_07898
