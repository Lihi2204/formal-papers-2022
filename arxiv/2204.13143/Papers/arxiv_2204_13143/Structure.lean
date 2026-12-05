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

public import Papers.arxiv_2204_13143.ChainsToPolygon
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IntermediateValue

/-!
# Structural Decomposition of `$x$-Monotone` Simple Polygons (`arXiv:2204.13143`)

Proves the converse structure theorem: every `IsXMonotone` `TauCeti.SimplePolygon` decomposes into
canonical floor and ceiling chains `chainsOf P hM : XMonotoneChains` with identical boundary and
closed region `polygonRegion P = (chainsOf P hM).region`. Also defines the paper's floor/ceiling
predicates, blocking predicates, boundary guard covers, and proves the vertex characterization of
half-guard visibility (`halfSees_iff_vertices`).

## Main definitions

* `Papers.arxiv_2204_13143.chainsOf`: canonical floor/ceiling chain decomposition of an
  `$x$-monotone` simple polygon.
* `Papers.arxiv_2204_13143.IsCeilingPoint`, `Papers.arxiv_2204_13143.IsFloorPoint`:
  ceiling and floor boundary predicates (Section 1.2).
* `Papers.arxiv_2204_13143.BlockedByFloor`, `Papers.arxiv_2204_13143.BlockedByCeiling`:
  floor and ceiling line-of-sight blocking predicates (Section 2.1).
* `Papers.arxiv_2204_13143.IsCeilingGuardCover`, `Papers.arxiv_2204_13143.IsFloorGuardCover`,
  `Papers.arxiv_2204_13143.IsBoundaryGuardCover`: boundary guard covers.

## Main results

* `Papers.arxiv_2204_13143.exists_chains_of_isXMonotone`
* `Papers.arxiv_2204_13143.halfSees_iff_region_bounds`
* `Papers.arxiv_2204_13143.halfSees_iff_not_blocked`
* `Papers.arxiv_2204_13143.halfSees_iff_vertices`
-/

public section

namespace Papers.arxiv_2204_13143

open Set Function Topology

/-! ### Cyclic Index Helpers for `finRotate` -/

private theorem iter_finRotate_val {n : ℕ} (a : Fin n) (r : ℕ) :
    ((finRotate n)^[r] a).val = (a.val + r) % n := by
  induction r with
  | zero => simp [Nat.mod_eq_of_lt a.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', finRotate_apply, Fin.val_add, ih]
    simp [Nat.add_assoc]

private theorem iter_finRotate_n {n : ℕ} (a : Fin n) :
    (finRotate n)^[n] a = a := by
  ext; rw [iter_finRotate_val, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private theorem iter_finRotate_cancel_symm {n : ℕ} (m : ℕ) (a : Fin n) :
    ((finRotate n).symm)^[m] ((finRotate n)^[m] a) = a := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      (finRotate n).symm_apply_apply, ihm]

private theorem iter_finRotate_symm_cancel {n : ℕ} (m : ℕ) (a : Fin n) :
    (finRotate n)^[m] (((finRotate n).symm)^[m] a) = a := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      (finRotate n).apply_symm_apply, ihm]

private theorem finRotate_symm_iter_succ {n : ℕ} (m : ℕ) (a : Fin n) :
    (finRotate n).symm ((finRotate n)^[m + 1] a) = (finRotate n)^[m] a := by
  rw [Function.iterate_succ_apply', (finRotate n).symm_apply_apply]

private theorem finRotate_iter_symm_succ {n : ℕ} (m : ℕ) (a : Fin n) :
    finRotate n (((finRotate n).symm)^[m + 1] a) = ((finRotate n).symm)^[m] a := by
  rw [Function.iterate_succ_apply', (finRotate n).apply_symm_apply]

private theorem iter_finRotate_eq_iff {n : ℕ} {a : Fin n} {r s : ℕ}
    (hr : r < n) (hs : s < n) :
    (finRotate n)^[r] a = (finRotate n)^[s] a ↔ r = s := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [iter_finRotate_val, iter_finRotate_val] at hv
    have ha := a.isLt
    by_cases h1 : a.val + r < n <;> by_cases h2 : a.val + s < n
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
    · have h2' : (a.val + s) % n = a.val + s - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at hv; omega
    · have h1' : (a.val + r) % n = a.val + r - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at hv; omega
    · have h1' : (a.val + r) % n = a.val + r - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (a.val + s) % n = a.val + s - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hv; omega
  · rintro rfl; rfl

private theorem iter_finRotate_mod_dist {n : ℕ} (a b : Fin n) :
    (finRotate n)^[(b.val + n - a.val) % n] a = b := by
  ext
  rw [iter_finRotate_val]
  have ha := a.isLt
  have hb := b.isLt
  have h1 : (a.val + (b.val + n - a.val) % n) % n = (a.val + (b.val + n - a.val)) % n :=
    Nat.add_mod_mod _ _ _
  rw [h1, show a.val + (b.val + n - a.val) = b.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private theorem iter_finRotate_symm_complement {n : ℕ} {a b : Fin n} {k : ℕ}
    (hk : k ≤ n) (hrot : (finRotate n)^[k] a = b) :
    ((finRotate n).symm)^[n - k] a = b := by
  have hk_back : (finRotate n)^[n - k] b = a := by
    rw [← hrot, ← Function.iterate_add_apply, show n - k + k = n by omega, iter_finRotate_n]
  rw [← hk_back, iter_finRotate_cancel_symm]

private theorem iter_finRotate_add_eq_self_imp {n : ℕ} {a : Fin n} {m : ℕ}
    (hm : m < 2 * n) (h : (finRotate n)^[m] a = a) : m = 0 ∨ m = n := by
  by_cases hlt : m < n
  · left
    have h0 : (finRotate n)^[0] a = a := rfl
    exact (iter_finRotate_eq_iff hlt a.pos).mp (h.trans h0.symm)
  · right
    have hsub : (finRotate n)^[m - n] a = (finRotate n)^[0] a := by
      have : (finRotate n)^[m - n] ((finRotate n)^[n] a) = (finRotate n)^[m] a := by
        rw [← Function.iterate_add_apply, show m - n + n = m by omega]
      rw [iter_finRotate_n] at this
      exact this.trans h
    have h0 := (iter_finRotate_eq_iff (by omega) a.pos).mp hsub
    omega

/-! ### No Vertical Edges and Unique Local Extrema -/

private theorem no_vertical_edge_of_isXMonotone
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    (i : Fin P.numVertices) :
    P.toPolygon i 0 ≠ P.toPolygon (finRotate P.numVertices i) 0 := by
  intro heq
  set a := P.toPolygon i
  set b := P.toPolygon (finRotate P.numVertices i)
  have hab : a ≠ b := P.isSimple.hasNondegenerateEdges i
  have hsub : AffineMap.lineMap a b '' Icc (0 : ℝ) 1 ⊆
      {p ∈ P.toPolygon.boundary ℝ | p 0 = a 0} := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Polygon.mem_boundary_iff.mpr ⟨i, ⟨t, ht, rfl⟩⟩, ?_⟩
    simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vsub_eq_sub, PiLp.sub_apply, vadd_eq_add]
    rw [← heq]
    ring
  have hinj : Function.Injective (AffineMap.lineMap a b : ℝ → EuclideanSpace ℝ (Fin 2)) :=
    AffineMap.lineMap_injective ℝ hab
  have hinf : ({p ∈ P.toPolygon.boundary ℝ | p 0 = a 0}).Infinite :=
    ((Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1)).image hinj.injOn).mono hsub
  have htop := hinf.encard_eq
  have hle := (isXMonotone_iff P).mp hM (a 0)
  rw [htop] at hle
  exact absurd hle (by decide)

private theorem exists_edge_crossing {n : ℕ} (f : Fin n → ℝ)
    (a : Fin n) (x0 : ℝ) (d : ℕ)
    (hstart : f a ≤ x0) (hend : x0 < f ((finRotate n)^[d] a)) :
    ∃ r < d, f ((finRotate n)^[r] a) ≤ x0 ∧ x0 < f ((finRotate n)^[r + 1] a) := by
  induction d with
  | zero => simp at hend; linarith
  | succ m ih =>
    by_cases hm : f ((finRotate n)^[m] a) ≤ x0
    · exact ⟨m, Nat.lt_succ_self m, hm, hend⟩
    · obtain ⟨r, hr, h1, h2⟩ := ih (lt_of_not_ge hm)
      exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩

private theorem exists_edge_crossing_rev {n : ℕ} (f : Fin n → ℝ)
    (a : Fin n) (x0 : ℝ) (d : ℕ)
    (hstart : f a ≤ x0) (hend : x0 < f (((finRotate n).symm)^[d] a)) :
    ∃ r < d, f (((finRotate n).symm)^[r] a) ≤ x0 ∧
      x0 < f (((finRotate n).symm)^[r + 1] a) := by
  induction d with
  | zero => simp at hend; linarith
  | succ m ih =>
    by_cases hm : f (((finRotate n).symm)^[m] a) ≤ x0
    · exact ⟨m, Nat.lt_succ_self m, hm, hend⟩
    · obtain ⟨r, hr, h1, h2⟩ := ih (lt_of_not_ge hm)
      exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩

private theorem interior_point_on_edge
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (i : Fin P.numVertices) {x0 : ℝ}
    (h1 : min (P.toPolygon i 0) (P.toPolygon (finRotate P.numVertices i) 0) < x0)
    (h2 : x0 < max (P.toPolygon i 0) (P.toPolygon (finRotate P.numVertices i) 0)) :
    ∃ p ∈ P.toPolygon.edgeSet ℝ i,
      p 0 = x0 ∧ p ≠ P.toPolygon i ∧ p ≠ P.toPolygon (finRotate P.numVertices i) := by
  set a := P.toPolygon i
  set b := P.toPolygon (finRotate P.numVertices i)
  have hne : a 0 ≠ b 0 := by
    intro heq
    rw [heq] at h1 h2
    rw [min_self] at h1
    rw [max_self] at h2
    linarith
  set t := (x0 - a 0) / (b 0 - a 0)
  have ht0 : 0 < t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le] at h1
      exact div_pos (sub_pos.mpr h1) (sub_pos.mpr hlt)
    · rw [max_eq_left hgt.le] at h2
      exact div_pos_of_neg_of_neg (sub_neg.mpr h2) (sub_neg.mpr hgt)
  have ht1 : t < 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at h2
      rw [div_lt_one (sub_pos.mpr hlt)]; linarith
    · rw [min_eq_right hgt.le] at h1
      rw [div_lt_iff_of_neg (sub_neg.mpr hgt)]; linarith
  have hd : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  have hcoord : AffineMap.lineMap a b t 0 = x0 := by
    simp only [AffineMap.lineMap_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      vsub_eq_sub, PiLp.sub_apply, vadd_eq_add, t]
    rw [div_mul_cancel₀ _ hd]; ring
  refine ⟨AffineMap.lineMap a b t, ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩, hcoord, ?_, ?_⟩
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hcoord] at h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_left hlt.le] at h1; linarith
    · rw [max_eq_left hgt.le] at h2; linarith
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    rw [hcoord] at h0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le] at h2; linarith
    · rw [min_eq_right hgt.le] at h1; linarith

private theorem unique_local_min_of_isXMonotone
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {i j : Fin P.numVertices}
    (hi : P.toPolygon i 0 ≤ P.toPolygon j 0)
    (hj1 : P.toPolygon j 0 < P.toPolygon (finRotate P.numVertices j) 0)
    (hj2 : P.toPolygon j 0 < P.toPolygon ((finRotate P.numVertices).symm j) 0) :
    i = j := by
  by_contra hij
  have hn3 : 3 ≤ P.numVertices := P.isSimple.three_le
  let xs : Fin P.numVertices → ℝ := fun u ↦ P.toPolygon u 0
  obtain ⟨k, -, hkmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin P.numVertices)) xs
    Finset.univ_nonempty
  have hjk : xs j < xs k :=
    lt_of_lt_of_le hj1 (hkmax (finRotate P.numVertices j) (Finset.mem_univ _))
  have hik : xs i < xs k := lt_of_le_of_lt hi hjk
  let dj : ℕ := (j.val + P.numVertices - i.val) % P.numVertices
  let dk : ℕ := (k.val + P.numVertices - i.val) % P.numVertices
  have hdj_lt : dj < P.numVertices := Nat.mod_lt _ (by omega)
  have hdk_lt : dk < P.numVertices := Nat.mod_lt _ (by omega)
  have hrot_j : (finRotate P.numVertices)^[dj] i = j := iter_finRotate_mod_dist i j
  have hrot_k : (finRotate P.numVertices)^[dk] i = k := iter_finRotate_mod_dist i k
  have hdj_pos : 0 < dj := by
    by_contra h0
    have hd0 : dj = 0 := by omega
    rw [hd0] at hrot_j
    exact hij hrot_j
  have hdk_pos : 0 < dk := by
    by_contra h0
    have hd0 : dk = 0 := by omega
    rw [hd0] at hrot_k
    change xs i < xs k at hik
    rw [← hrot_k] at hik
    exact lt_irrefl _ hik
  have hdj_ne_dk : dj ≠ dk := by
    intro heq
    have : j = k := by rw [← hrot_j, ← hrot_k, heq]
    rw [this] at hjk
    exact lt_irrefl _ hjk
  have hcross : ∃ e : Fin P.numVertices, e ≠ j ∧ e ≠ (finRotate P.numVertices).symm j ∧
      min (xs e) (xs (finRotate P.numVertices e)) ≤ xs j ∧
      xs j < max (xs e) (xs (finRotate P.numVertices e)) := by
    rcases lt_or_gt_of_ne hdj_ne_dk with hlt | hgt
    · have hrev_k : ((finRotate P.numVertices).symm)^[P.numVertices - dk] i = k :=
        iter_finRotate_symm_complement hdk_lt.le hrot_k
      obtain ⟨r, hr, h1, h2⟩ := exists_edge_crossing_rev xs i (xs j) (P.numVertices - dk) hi
        (by rw [hrev_k]; exact hjk)
      set e := ((finRotate P.numVertices).symm)^[r + 1] i
      have hrote : finRotate P.numVertices e = ((finRotate P.numVertices).symm)^[r] i :=
        finRotate_iter_symm_succ r i
      have hne_j : e ≠ j := by
        intro heq
        have hstep : (finRotate P.numVertices)^[r + 1 + dj] i = i := by
          rw [Function.iterate_add_apply, hrot_j, ← heq]
          exact iter_finRotate_symm_cancel (r + 1) i
        rcases iter_finRotate_add_eq_self_imp (by omega) hstep with h0 | hn <;> omega
      have hne_prev : e ≠ (finRotate P.numVertices).symm j := by
        intro heq
        have hstep : (finRotate P.numVertices)^[r + dj] i = i := by
          rw [Function.iterate_add_apply, hrot_j]
          have hje : ((finRotate P.numVertices).symm)^[r] i = j := by
            rw [← hrote, heq, (finRotate P.numVertices).apply_symm_apply]
          rw [← hje]
          exact iter_finRotate_symm_cancel r i
        rcases iter_finRotate_add_eq_self_imp (by omega) hstep with h0 | hn <;> omega
      exact ⟨e, hne_j, hne_prev, by rw [hrote]; exact (min_le_right _ _).trans h1,
        by rw [hrote]; exact lt_of_lt_of_le h2 (le_max_left _ _)⟩
    · obtain ⟨r, hr, h1, h2⟩ := exists_edge_crossing xs i (xs j) dk hi
        (by rw [hrot_k]; exact hjk)
      set e := (finRotate P.numVertices)^[r] i
      have hrote : finRotate P.numVertices e = (finRotate P.numVertices)^[r + 1] i :=
        (Function.iterate_succ_apply' (finRotate P.numVertices) r i).symm
      have hne_j : e ≠ j := by
        intro heq
        have := (iter_finRotate_eq_iff (by omega) hdj_lt).mp (heq.trans hrot_j.symm)
        omega
      have hne_prev : e ≠ (finRotate P.numVertices).symm j := by
        intro heq
        have hstep : (finRotate P.numVertices)^[r + 1] i = (finRotate P.numVertices)^[dj] i := by
          rw [← hrote, heq, (finRotate P.numVertices).apply_symm_apply, hrot_j]
        have := (iter_finRotate_eq_iff (by omega) hdj_lt).mp hstep
        omega
      exact ⟨e, hne_j, hne_prev, (min_le_left _ _).trans h1,
        by rw [hrote]; exact lt_of_lt_of_le h2 (le_max_right _ _)⟩
  obtain ⟨e, hej, heprev, he1, he2⟩ := hcross
  set x0 := (xs j + min (min (xs (finRotate P.numVertices j))
      (xs ((finRotate P.numVertices).symm j))) (max (xs e) (xs (finRotate P.numVertices e)))) / 2
  have hx_gt : xs j < x0 := by
    have : xs j < min (min (xs (finRotate P.numVertices j))
        (xs ((finRotate P.numVertices).symm j))) (max (xs e) (xs (finRotate P.numVertices e))) :=
      lt_min (lt_min hj1 hj2) he2
    dsimp only [x0]; linarith
  have hx_lt1 : x0 < xs (finRotate P.numVertices j) := by
    have : min (min (xs (finRotate P.numVertices j)) (xs ((finRotate P.numVertices).symm j)))
        (max (xs e) (xs (finRotate P.numVertices e))) ≤ xs (finRotate P.numVertices j) :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [x0]; linarith
  have hx_lt2 : x0 < xs ((finRotate P.numVertices).symm j) := by
    have : min (min (xs (finRotate P.numVertices j)) (xs ((finRotate P.numVertices).symm j)))
        (max (xs e) (xs (finRotate P.numVertices e))) ≤ xs ((finRotate P.numVertices).symm j) :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [x0]; linarith
  have hx_lt3 : x0 < max (xs e) (xs (finRotate P.numVertices e)) := by
    have : min (min (xs (finRotate P.numVertices j)) (xs ((finRotate P.numVertices).symm j)))
        (max (xs e) (xs (finRotate P.numVertices e))) ≤
        max (xs e) (xs (finRotate P.numVertices e)) :=
      min_le_right _ _
    dsimp only [x0]; linarith
  obtain ⟨p1, hp1_e, hp1_x, hp1_a, -⟩ := interior_point_on_edge (P := P) j
    (by simp only [min_eq_left hj1.le]; exact hx_gt)
    (by simp only [max_eq_right hj1.le]; exact hx_lt1)
  obtain ⟨p2, hp2_e, hp2_x, hp2_a, -⟩ :=
    interior_point_on_edge (P := P) ((finRotate P.numVertices).symm j)
      (by simp only [(finRotate P.numVertices).apply_symm_apply, min_eq_right hj2.le]; exact hx_gt)
      (by simp only [(finRotate P.numVertices).apply_symm_apply, max_eq_left hj2.le]; exact hx_lt2)
  obtain ⟨p3, hp3_e, hp3_x, hp3_a, -⟩ := interior_point_on_edge (P := P) e
    (lt_of_le_of_lt he1 hx_gt) hx_lt3
  have hj_ne_prev : j ≠ (finRotate P.numVertices).symm j := by
    intro h
    have h1 : (finRotate P.numVertices)^[1] j = (finRotate P.numVertices)^[0] j := by
      simp only [Function.iterate_one, Function.iterate_zero, id_eq]
      exact (congrArg (finRotate P.numVertices) h).trans
        ((finRotate P.numVertices).apply_symm_apply j)
    have := (iter_finRotate_eq_iff (by omega) (by omega)).mp h1
    omega
  have h12 : p1 ≠ p2 := by
    rintro rfl
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hj_ne_prev hp1_e hp2_e with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact hp2_a hp
    · exact hp1_a hp
  have h13 : p1 ≠ p3 := by
    rintro rfl
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hej.symm hp1_e hp3_e with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact hp3_a hp
    · exact hp1_a hp
  have h23 : p2 ≠ p3 := by
    rintro rfl
    rcases P.isSimple.eq_vertex_of_mem_edgeSet heprev.symm hp2_e hp3_e with ⟨-, hp⟩ | ⟨-, hp⟩
    · exact hp3_a hp
    · exact hp2_a hp
  have hsub : ({p1, p2, p3} : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {p ∈ P.toPolygon.boundary ℝ | p 0 = x0} := by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨Polygon.mem_boundary_iff.mpr ⟨j, hp1_e⟩, hp1_x⟩
    · exact ⟨Polygon.mem_boundary_iff.mpr ⟨(finRotate P.numVertices).symm j, hp2_e⟩, hp2_x⟩
    · exact ⟨Polygon.mem_boundary_iff.mpr ⟨e, hp3_e⟩, hp3_x⟩
  have hcard : ({p1, p2, p3} : Set (EuclideanSpace ℝ (Fin 2))).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23]
    norm_num
  have hle := (Set.encard_le_encard hsub).trans ((isXMonotone_iff P).mp hM x0)
  rw [hcard] at hle
  exact absurd hle (by decide)

private theorem unique_local_max_of_isXMonotone
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {i j : Fin P.numVertices}
    (hi : P.toPolygon j 0 ≤ P.toPolygon i 0)
    (hj1 : P.toPolygon (finRotate P.numVertices j) 0 < P.toPolygon j 0)
    (hj2 : P.toPolygon ((finRotate P.numVertices).symm j) 0 < P.toPolygon j 0) :
    i = j := by
  let P' : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)) :=
    { numVertices := P.numVertices
      toPolygon := P.toPolygon.map reflectX.toAffineIsometryEquiv.toAffineMap
      isSimple := P.isSimple.map reflectX.injective }
  have hvert : ∀ u : Fin P.numVertices, P'.toPolygon u = reflectX (P.toPolygon u) := fun u ↦
    Polygon.map_apply _ P.toPolygon u
  have hM' : IsXMonotone P' := by
    rw [isXMonotone_iff]
    intro x
    have hmap : {p ∈ P'.toPolygon.boundary ℝ | p 0 = x} =
        reflectX '' {p ∈ P.toPolygon.boundary ℝ | p 0 = -x} := by
      ext q
      constructor
      · rintro ⟨hq, hqx⟩
        rw [Polygon.boundary_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        have hqx' : reflectX p 0 = x := hqx
        rw [reflectX_zero] at hqx'
        linarith
      · rintro ⟨p, ⟨hp, hpx⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [Polygon.boundary_map]; exact ⟨p, hp, rfl⟩
        · rw [reflectX_zero]; linarith
    rw [hmap, reflectX.injective.injOn.encard_image]
    exact (isXMonotone_iff P).mp hM (-x)
  exact unique_local_min_of_isXMonotone (P := P') hM'
    (by simp only [hvert, reflectX_zero]; linarith)
    (by simp only [hvert, reflectX_zero]; linarith)
    (by simp only [hvert, reflectX_zero]; linarith)

/-! ### Factored Chain-Decomposition Helpers -/

private theorem forward_chain_strictly_increasing
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {iL iR : Fin P.numVertices}
    (hmin : ∀ u : Fin P.numVertices, P.toPolygon iL 0 ≤ P.toPolygon u 0)
    (hmax : ∀ u : Fin P.numVertices, P.toPolygon u 0 ≤ P.toPolygon iR 0)
    {k : ℕ} (hk_lt : k < P.numVertices) (hrot_k : (finRotate P.numVertices)^[k] iL = iR) :
    ∀ r < k, P.toPolygon ((finRotate P.numVertices)^[r] iL) 0 <
      P.toPolygon ((finRotate P.numVertices)^[r + 1] iL) 0 := by
  have hnv := no_vertical_edge_of_isXMonotone hM
  intro r hr
  induction r with
  | zero =>
    exact lt_of_le_of_ne (hmin (finRotate P.numVertices iL)) (hnv iL)
  | succ m ih =>
    have hprev := ih (by omega)
    set u := (finRotate P.numVertices)^[m + 1] iL
    have hprev' : P.toPolygon ((finRotate P.numVertices).symm u) 0 < P.toPolygon u 0 := by
      rw [show (finRotate P.numVertices).symm u = (finRotate P.numVertices)^[m] iL from
        finRotate_symm_iter_succ m iL]
      exact hprev
    rcases lt_or_gt_of_ne (hnv u) with hlt | hgt
    · rw [Function.iterate_succ_apply']
      exact hlt
    · have hu_eq : iR = u := unique_local_max_of_isXMonotone hM (hmax u) hgt hprev'
      have heq := (iter_finRotate_eq_iff hk_lt (by omega)).mp (hrot_k.trans hu_eq)
      omega

private theorem backward_chain_strictly_increasing
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {iL iR : Fin P.numVertices}
    (hmin : ∀ u : Fin P.numVertices, P.toPolygon iL 0 ≤ P.toPolygon u 0)
    (hmax : ∀ u : Fin P.numVertices, P.toPolygon u 0 ≤ P.toPolygon iR 0)
    {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < P.numVertices)
    (hrev_nk : ((finRotate P.numVertices).symm)^[P.numVertices - k] iL = iR) :
    ∀ r < P.numVertices - k, P.toPolygon (((finRotate P.numVertices).symm)^[r] iL) 0 <
      P.toPolygon (((finRotate P.numVertices).symm)^[r + 1] iL) 0 := by
  have hnv := no_vertical_edge_of_isXMonotone hM
  intro r hr
  induction r with
  | zero =>
    have hne := hnv ((finRotate P.numVertices).symm iL)
    rw [(finRotate P.numVertices).apply_symm_apply] at hne
    exact lt_of_le_of_ne (hmin ((finRotate P.numVertices).symm iL)) hne.symm
  | succ m ih =>
    have hprev := ih (by omega)
    set u := ((finRotate P.numVertices).symm)^[m + 1] iL
    have hprev' : P.toPolygon (finRotate P.numVertices u) 0 < P.toPolygon u 0 := by
      rw [show finRotate P.numVertices u = ((finRotate P.numVertices).symm)^[m] iL from
        finRotate_iter_symm_succ m iL]
      exact hprev
    have hne_u : P.toPolygon ((finRotate P.numVertices).symm u) 0 ≠ P.toPolygon u 0 := by
      have := hnv ((finRotate P.numVertices).symm u)
      rwa [(finRotate P.numVertices).apply_symm_apply] at this
    rcases lt_or_gt_of_ne hne_u with hlt | hgt
    · have hu_eq : iR = u := unique_local_max_of_isXMonotone hM (hmax u) hprev' hlt
      have h1 : (finRotate P.numVertices)^[P.numVertices - k] u = iL := by
        rw [← hu_eq, ← hrev_nk]
        exact iter_finRotate_symm_cancel (P.numVertices - k) iL
      have h2 : (finRotate P.numVertices)^[m + 1] u = iL :=
        iter_finRotate_symm_cancel (m + 1) iL
      have heq := (iter_finRotate_eq_iff (by omega) (by omega)).mp (h1.trans h2.symm)
      omega
    · rw [Function.iterate_succ_apply']
      exact hgt

private theorem pairwise_strict_of_step {f : ℕ → ℝ × ℝ} {m : ℕ}
    (hstep : ∀ r < m, (f r).1 < (f (r + 1)).1) :
    ((List.range (m + 1)).map f).Pairwise (fun a b ↦ a.1 < b.1) := by
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  simp only [List.length_map, List.length_range] at ha hb
  simp only [List.getElem_map, List.getElem_range]
  have hmono : ∀ d, a + 1 + d ≤ m → (f (a + 1)).1 ≤ (f (a + 1 + d)).1 := by
    intro d hd
    induction d with
    | zero => exact le_rfl
    | succ d ihd => exact (ihd (by omega)).trans (hstep (a + 1 + d) (by omega)).le
  have hrest := hmono (b - (a + 1)) (by omega)
  rw [show a + 1 + (b - (a + 1)) = b by omega] at hrest
  exact lt_of_lt_of_le (hstep a (by omega)) hrest

private theorem boundary_eq_union_chains
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))}
    {iL iR : Fin P.numVertices} {k : ℕ} (hk_pos : 0 < k) (hk_lt : k < P.numVertices)
    (hrot_k : (finRotate P.numVertices)^[k] iL = iR)
    (hrev_nk : ((finRotate P.numVertices).symm)^[P.numVertices - k] iL = iR)
    (hfwd_step : ∀ r < k, P.toPolygon ((finRotate P.numVertices)^[r] iL) 0 <
      P.toPolygon ((finRotate P.numVertices)^[r + 1] iL) 0)
    (hbwd_step : ∀ r < P.numVertices - k, P.toPolygon (((finRotate P.numVertices).symm)^[r] iL) 0 <
      P.toPolygon (((finRotate P.numVertices).symm)^[r + 1] iL) 0) :
    let L1 : List (ℝ × ℝ) := (List.range (k + 1)).map fun r ↦
      let v := P.toPolygon ((finRotate P.numVertices)^[r] iL); (v 0, v 1)
    let L2 : List (ℝ × ℝ) := (List.range (P.numVertices - k + 1)).map fun r ↦
      let v := P.toPolygon (((finRotate P.numVertices).symm)^[r] iL); (v 0, v 1)
    P.toPolygon.boundary ℝ =
      {p | P.toPolygon iL 0 ≤ p 0 ∧ p 0 ≤ P.toPolygon iR 0 ∧
        (p 1 = evalPL L1 (p 0) ∨ p 1 = evalPL L2 (p 0))} := by
  intro L1 L2
  have hL1_len : L1.length = k + 1 := by simp [L1]
  have hL2_len : L2.length = P.numVertices - k + 1 := by simp [L2]
  have hL1_sorted : L1.Pairwise (fun a b ↦ a.1 < b.1) := pairwise_strict_of_step hfwd_step
  have hL2_sorted : L2.Pairwise (fun a b ↦ a.1 < b.1) := pairwise_strict_of_step hbwd_step
  have hL1_ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL2_ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL1_head : L1.head hL1_ne = (P.toPolygon iL 0, P.toPolygon iL 1) := by
    rw [List.head_eq_getElem]; simp [L1]
  have hL2_head : L2.head hL2_ne = (P.toPolygon iL 0, P.toPolygon iL 1) := by
    rw [List.head_eq_getElem]; simp [L2]
  have hL1_last : L1.getLast hL1_ne = (P.toPolygon iR 0, P.toPolygon iR 1) := by
    rw [List.getLast_eq_getElem]; simp [L1, hrot_k]
  have hL2_last : L2.getLast hL2_ne = (P.toPolygon iR 0, P.toPolygon iR 1) := by
    rw [List.getLast_eq_getElem]; simp [L2, hrev_nk]
  ext p
  rw [Polygon.mem_boundary_iff]
  constructor
  · rintro ⟨e, he⟩
    change p ∈ P.toPolygon.edgeSet ℝ e at he
    let d := (e.val + P.numVertices - iL.val) % P.numVertices
    have hd_lt : d < P.numVertices := Nat.mod_lt _ (by omega)
    have hrot_d : (finRotate P.numVertices)^[d] iL = e := iter_finRotate_mod_dist iL e
    by_cases hdk : d < k
    · have hd1 : d < L1.length := by omega
      have hd2 : d + 1 < L1.length := by omega
      have h0len : 0 < L1.length := by omega
      have hklen : k < L1.length := by omega
      have hpt1 : P.toPolygon e = mkPlane (L1[d]'hd1).1 (L1[d]'hd1).2 := by
        simp [L1, hrot_d, mkPlane_eta]
      have hpt2 : P.toPolygon (finRotate P.numVertices e) =
          mkPlane (L1[d + 1]'hd2).1 (L1[d + 1]'hd2).2 := by
        simp [L1, ← hrot_d, Function.iterate_succ_apply', mkPlane_eta]
      have hlt : (L1[d]'hd1).1 < (L1[d + 1]'hd2).1 :=
        pairwise_lt_getElem hL1_sorted hd1 hd2 (by omega)
      have he' : p ∈ affineSegment ℝ (mkPlane (L1[d]'hd1).1 (L1[d]'hd1).2)
          (mkPlane (L1[d + 1]'hd2).1 (L1[d + 1]'hd2).2) := by
        rw [← hpt1, ← hpt2]; exact he
      rw [mem_affineSegment_plane_iff hlt] at he'
      have h0 : (L1[0]'h0len).1 ≤ (L1[d]'hd1).1 :=
        sorted_x_le_of_le hL1_sorted h0len hd1 (Nat.zero_le d)
      have h0' : (L1[0]'h0len).1 = P.toPolygon iL 0 := by simp [L1]
      have hk0 : (L1[d + 1]'hd2).1 ≤ (L1[k]'hklen).1 :=
        sorted_x_le_of_le hL1_sorted hd2 hklen (by omega)
      have hk' : (L1[k]'hklen).1 = P.toPolygon iR 0 := by simp [L1, hrot_k]
      refine ⟨by linarith [he'.1], by linarith [he'.2.1], .inl ?_⟩
      rw [he'.2.2]
      exact (evalPLField_on_edge hL1_sorted hd2 he'.1 he'.2.1).symm
    · let r := P.numVertices - 1 - d
      have hr_lt : r < P.numVertices - k := by omega
      have hr1 : r < L2.length := by omega
      have hr2 : r + 1 < L2.length := by omega
      have h0len : 0 < L2.length := by omega
      have hklen : P.numVertices - k < L2.length := by omega
      have he_rev : ((finRotate P.numVertices).symm)^[r + 1] iL = e := by
        have hcomp : (finRotate P.numVertices)^[r + 1] e = iL := by
          rw [← hrot_d, ← Function.iterate_add_apply, show r + 1 + d = P.numVertices by omega,
            iter_finRotate_n]
        rw [← hcomp, iter_finRotate_cancel_symm]
      have hpt1 : P.toPolygon (finRotate P.numVertices e) =
          mkPlane (L2[r]'hr1).1 (L2[r]'hr1).2 := by
        have hfe : finRotate P.numVertices e = ((finRotate P.numVertices).symm)^[r] iL := by
          rw [← he_rev, finRotate_iter_symm_succ]
        simp [L2, hfe, mkPlane_eta]
      have hpt2 : P.toPolygon e = mkPlane (L2[r + 1]'hr2).1 (L2[r + 1]'hr2).2 := by
        simp [L2, he_rev, mkPlane_eta]
      have hlt : (L2[r]'hr1).1 < (L2[r + 1]'hr2).1 :=
        pairwise_lt_getElem hL2_sorted hr1 hr2 (by omega)
      have he' : p ∈ affineSegment ℝ (mkPlane (L2[r]'hr1).1 (L2[r]'hr1).2)
          (mkPlane (L2[r + 1]'hr2).1 (L2[r + 1]'hr2).2) := by
        rw [affineSegment_comm, ← hpt2, ← hpt1]; exact he
      rw [mem_affineSegment_plane_iff hlt] at he'
      have h0 : (L2[0]'h0len).1 ≤ (L2[r]'hr1).1 :=
        sorted_x_le_of_le hL2_sorted h0len hr1 (Nat.zero_le r)
      have h0' : (L2[0]'h0len).1 = P.toPolygon iL 0 := by simp [L2]
      have hk0 : (L2[r + 1]'hr2).1 ≤ (L2[P.numVertices - k]'hklen).1 :=
        sorted_x_le_of_le hL2_sorted hr2 hklen (by omega)
      have hk' : (L2[P.numVertices - k]'hklen).1 = P.toPolygon iR 0 := by simp [L2, hrev_nk]
      refine ⟨by linarith [he'.1], by linarith [he'.2.1], .inr ?_⟩
      rw [he'.2.2]
      exact (evalPLField_on_edge hL2_sorted hr2 he'.1 he'.2.1).symm
  · rintro ⟨hx1, hx2, hy | hy⟩
    · obtain ⟨r, hr, h1, h2⟩ := exists_edge_of_mem_Icc (x := p 0) (by omega) hL1_sorted
        (by rw [hL1_head]; exact hx1) (by rw [hL1_last]; exact hx2)
      have hlt : L1[r].1 < L1[r + 1].1 :=
        pairwise_lt_getElem hL1_sorted (by omega) hr (by omega)
      have hev := evalPLField_on_edge hL1_sorted hr h1 h2
      have hmem : p ∈ affineSegment ℝ (mkPlane L1[r].1 L1[r].2) (mkPlane L1[r + 1].1 L1[r + 1].2) :=
        (mem_affineSegment_plane_iff hlt).mpr ⟨h1, h2, by rw [hy]; exact hev⟩
      have hpt1 : mkPlane L1[r].1 L1[r].2 = P.toPolygon ((finRotate P.numVertices)^[r] iL) := by
        simp [L1, mkPlane_eta]
      have hpt2 : mkPlane L1[r + 1].1 L1[r + 1].2 =
          P.toPolygon (finRotate P.numVertices ((finRotate P.numVertices)^[r] iL)) := by
        simp [L1, mkPlane_eta, Function.iterate_succ_apply']
      refine ⟨(finRotate P.numVertices)^[r] iL, ?_⟩
      change p ∈ P.toPolygon.edgeSet ℝ ((finRotate P.numVertices)^[r] iL)
      rwa [Polygon.edgeSet, ← hpt1, ← hpt2]
    · obtain ⟨r, hr, h1, h2⟩ := exists_edge_of_mem_Icc (x := p 0) (by omega) hL2_sorted
        (by rw [hL2_head]; exact hx1) (by rw [hL2_last]; exact hx2)
      have hlt : L2[r].1 < L2[r + 1].1 :=
        pairwise_lt_getElem hL2_sorted (by omega) hr (by omega)
      have hev := evalPLField_on_edge hL2_sorted hr h1 h2
      have hmem : p ∈ affineSegment ℝ (mkPlane L2[r].1 L2[r].2) (mkPlane L2[r + 1].1 L2[r + 1].2) :=
        (mem_affineSegment_plane_iff hlt).mpr ⟨h1, h2, by rw [hy]; exact hev⟩
      have hpt1 : mkPlane L2[r].1 L2[r].2 =
          P.toPolygon (finRotate P.numVertices (((finRotate P.numVertices).symm)^[r + 1] iL)) := by
        rw [finRotate_iter_symm_succ]; simp [L2, mkPlane_eta]
      have hpt2 : mkPlane L2[r + 1].1 L2[r + 1].2 =
          P.toPolygon (((finRotate P.numVertices).symm)^[r + 1] iL) := by
        simp [L2, mkPlane_eta]
      refine ⟨((finRotate P.numVertices).symm)^[r + 1] iL, ?_⟩
      change p ∈ P.toPolygon.edgeSet ℝ (((finRotate P.numVertices).symm)^[r + 1] iL)
      rw [Polygon.edgeSet, ← hpt1, ← hpt2, affineSegment_comm]
      exact hmem

/-- **Structure Theorem**: every `$x$-monotone` simple polygon `P` admits a piecewise-linear
floor/ceiling chain decomposition `C : XMonotoneChains` with identical boundary and closed region
`polygonRegion P = C.region`, and `C.floor.length + C.ceil.length - 2 = P.numVertices`. -/
theorem exists_chains_of_isXMonotone
    (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))) (hM : IsXMonotone P) :
    ∃ C : XMonotoneChains,
      P.toPolygon.boundary ℝ = C.toSimplePolygon.toPolygon.boundary ℝ ∧
      polygonRegion P = C.region ∧
      C.floor.length + C.ceil.length - 2 = P.numVertices := by
  have hn3 : 3 ≤ P.numVertices := P.isSimple.three_le
  let xs : Fin P.numVertices → ℝ := fun u ↦ P.toPolygon u 0
  have hnv := no_vertical_edge_of_isXMonotone hM
  obtain ⟨iL, -, hmin_s⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin P.numVertices)) xs
    Finset.univ_nonempty
  obtain ⟨iR, -, hmax_s⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin P.numVertices)) xs
    Finset.univ_nonempty
  have hmin : ∀ u, P.toPolygon iL 0 ≤ P.toPolygon u 0 := fun u ↦ hmin_s u (Finset.mem_univ u)
  have hmax : ∀ u, P.toPolygon u 0 ≤ P.toPolygon iR 0 := fun u ↦ hmax_s u (Finset.mem_univ u)
  have hne_LR : iL ≠ iR := by
    intro heq
    have h1 := hmin (finRotate P.numVertices iL)
    have h2 := hmax (finRotate P.numVertices iL)
    rw [← heq] at h2
    exact hnv iL (le_antisymm h1 h2)
  let k : ℕ := (iR.val + P.numVertices - iL.val) % P.numVertices
  have hk_lt : k < P.numVertices := Nat.mod_lt _ (by omega)
  have hrot_k : (finRotate P.numVertices)^[k] iL = iR := iter_finRotate_mod_dist iL iR
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hrot_k
    exact hne_LR hrot_k
  have hrev_nk : ((finRotate P.numVertices).symm)^[P.numVertices - k] iL = iR :=
    iter_finRotate_symm_complement hk_lt.le hrot_k
  have hfwd_step := forward_chain_strictly_increasing hM hmin hmax hk_lt hrot_k
  have hbwd_step := backward_chain_strictly_increasing hM hmin hmax hk_pos hk_lt hrev_nk
  let L1 : List (ℝ × ℝ) := (List.range (k + 1)).map fun r ↦
    let v := P.toPolygon ((finRotate P.numVertices)^[r] iL); (v 0, v 1)
  let L2 : List (ℝ × ℝ) := (List.range (P.numVertices - k + 1)).map fun r ↦
    let v := P.toPolygon (((finRotate P.numVertices).symm)^[r] iL); (v 0, v 1)
  have hL1_len : L1.length = k + 1 := by simp [L1]
  have hL2_len : L2.length = P.numVertices - k + 1 := by simp [L2]
  have hL1_sorted : L1.Pairwise (fun a b ↦ a.1 < b.1) := pairwise_strict_of_step hfwd_step
  have hL2_sorted : L2.Pairwise (fun a b ↦ a.1 < b.1) := pairwise_strict_of_step hbwd_step
  have hL1_ne : L1 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL2_ne : L2 ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hL1_head : L1.head hL1_ne = (P.toPolygon iL 0, P.toPolygon iL 1) := by
    rw [List.head_eq_getElem]; simp [L1]
  have hL2_head : L2.head hL2_ne = (P.toPolygon iL 0, P.toPolygon iL 1) := by
    rw [List.head_eq_getElem]; simp [L2]
  have hL1_last : L1.getLast hL1_ne = (P.toPolygon iR 0, P.toPolygon iR 1) := by
    rw [List.getLast_eq_getElem]; simp [L1, hrot_k]
  have hL2_last : L2.getLast hL2_ne = (P.toPolygon iR 0, P.toPolygon iR 1) := by
    rw [List.getLast_eq_getElem]; simp [L2, hrev_nk]
  have hL1_edge : ∀ x, xs iL ≤ x → x ≤ xs iR →
      ∃ r < k, mkPlane x (evalPL L1 x) ∈
        P.toPolygon.edgeSet ℝ ((finRotate P.numVertices)^[r] iL) := by
    intro x hx1 hx2
    obtain ⟨r, hr, h1, h2⟩ := exists_edge_of_mem_Icc (x := x) (by omega) hL1_sorted
      (by rw [hL1_head]; exact hx1) (by rw [hL1_last]; exact hx2)
    have hrk : r < k := by rw [hL1_len] at hr; omega
    refine ⟨r, hrk, ?_⟩
    have hlt : L1[r].1 < L1[r + 1].1 := pairwise_lt_getElem hL1_sorted (by omega) hr (by omega)
    have hev := evalPLField_on_edge hL1_sorted hr h1 h2
    have hmem : mkPlane x (evalPL L1 x) ∈
        affineSegment ℝ (mkPlane L1[r].1 L1[r].2) (mkPlane L1[r + 1].1 L1[r + 1].2) :=
      (mem_affineSegment_plane_iff hlt).mpr ⟨h1, h2, hev⟩
    have hpt1 : mkPlane L1[r].1 L1[r].2 = P.toPolygon ((finRotate P.numVertices)^[r] iL) := by
      simp [L1, mkPlane_eta]
    have hpt2 : mkPlane L1[r + 1].1 L1[r + 1].2 =
        P.toPolygon (finRotate P.numVertices ((finRotate P.numVertices)^[r] iL)) := by
      simp [L1, mkPlane_eta, Function.iterate_succ_apply']
    rwa [Polygon.edgeSet, ← hpt1, ← hpt2]
  have hL2_edge : ∀ x, xs iL ≤ x → x ≤ xs iR →
      ∃ r < P.numVertices - k, mkPlane x (evalPL L2 x) ∈
        P.toPolygon.edgeSet ℝ (((finRotate P.numVertices).symm)^[r + 1] iL) := by
    intro x hx1 hx2
    obtain ⟨r, hr, h1, h2⟩ := exists_edge_of_mem_Icc (x := x) (by omega) hL2_sorted
      (by rw [hL2_head]; exact hx1) (by rw [hL2_last]; exact hx2)
    have hrk : r < P.numVertices - k := by rw [hL2_len] at hr; omega
    refine ⟨r, hrk, ?_⟩
    have hlt : L2[r].1 < L2[r + 1].1 := pairwise_lt_getElem hL2_sorted (by omega) hr (by omega)
    have hev := evalPLField_on_edge hL2_sorted hr h1 h2
    have hmem : mkPlane x (evalPL L2 x) ∈
        affineSegment ℝ (mkPlane L2[r].1 L2[r].2) (mkPlane L2[r + 1].1 L2[r + 1].2) :=
      (mem_affineSegment_plane_iff hlt).mpr ⟨h1, h2, hev⟩
    have hpt1 : mkPlane L2[r].1 L2[r].2 =
        P.toPolygon (finRotate P.numVertices (((finRotate P.numVertices).symm)^[r + 1] iL)) := by
      rw [finRotate_iter_symm_succ]; simp [L2, mkPlane_eta]
    have hpt2 : mkPlane L2[r + 1].1 L2[r + 1].2 =
        P.toPolygon (((finRotate P.numVertices).symm)^[r + 1] iL) := by
      simp [L2, mkPlane_eta]
    rw [Polygon.edgeSet, ← hpt1, ← hpt2, affineSegment_comm]
    exact hmem
  have hdisj_int : ∀ x, xs iL < x → x < xs iR → evalPL L1 x ≠ evalPL L2 x := by
    intro x hx1 hx2 heq
    obtain ⟨r1, hr1, hm1⟩ := hL1_edge x hx1.le hx2.le
    obtain ⟨r2, hr2, hm2⟩ := hL2_edge x hx1.le hx2.le
    rw [heq] at hm1
    set e1 := (finRotate P.numVertices)^[r1] iL
    set e2 := ((finRotate P.numVertices).symm)^[r2 + 1] iL
    have hne_e : e1 ≠ e2 := by
      intro h
      have hstep : (finRotate P.numVertices)^[r2 + 1 + r1] iL = iL := by
        rw [Function.iterate_add_apply]
        change (finRotate P.numVertices)^[r2 + 1] e1 = iL
        rw [h]
        exact iter_finRotate_symm_cancel (r2 + 1) iL
      rcases iter_finRotate_add_eq_self_imp (by omega) hstep with h0 | hn <;> omega
    rcases P.isSimple.eq_vertex_of_mem_edgeSet hne_e hm1 hm2 with ⟨hrot, hpt⟩ | ⟨hrot, hpt⟩
    · have hstep : (finRotate P.numVertices)^[r2 + 1 + (r1 + 1)] iL = iL := by
        rw [Function.iterate_add_apply,
          show (finRotate P.numVertices)^[r1 + 1] iL = finRotate P.numVertices e1 from
            Function.iterate_succ_apply' _ _ _,
          ← hrot]
        exact iter_finRotate_symm_cancel (r2 + 1) iL
      have hr12 : r1 + 1 = k ∧ r2 + 1 = P.numVertices - k := by
        rcases iter_finRotate_add_eq_self_imp (by omega) hstep with h0 | hn <;> omega
      have he2R : e2 = iR := by
        change ((finRotate P.numVertices).symm)^[r2 + 1] iL = iR
        rw [hr12.2, hrev_nk]
      have hx_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpt
      rw [mkPlane_zero, he2R] at hx_eq
      exact hx2.ne hx_eq
    · have hstep : (finRotate P.numVertices)^[r2 + r1] iL = iL := by
        rw [Function.iterate_add_apply]
        change (finRotate P.numVertices)^[r2] e1 = iL
        rw [hrot]
        have hfe2 : finRotate P.numVertices e2 = ((finRotate P.numVertices).symm)^[r2] iL :=
          finRotate_iter_symm_succ r2 iL
        rw [hfe2]
        exact iter_finRotate_symm_cancel r2 iL
      have hr10 : r1 = 0 := by
        rcases iter_finRotate_add_eq_self_imp (by omega) hstep with h0 | hn <;> omega
      have he1L : e1 = iL := by dsimp [e1]; rw [hr10]; rfl
      have hx_eq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpt
      rw [mkPlane_zero, he1L] at hx_eq
      exact hx1.ne' hx_eq
  have hxLR : xs iL < xs iR := lt_of_lt_of_le (hfwd_step 0 hk_pos) (hmax _)
  set xm := (xs iL + xs iR) / 2
  have hxm_mem : xm ∈ Ioo (xs iL) (xs iR) := ⟨by dsimp [xm]; linarith, by dsimp [xm]; linarith⟩
  have hmid_ne : evalPL L1 xm ≠ evalPL L2 xm := hdisj_int xm hxm_mem.1 hxm_mem.2
  have hsign : (∀ x, xs iL < x → x < xs iR → evalPL L1 x < evalPL L2 x) ∨
      (∀ x, xs iL < x → x < xs iR → evalPL L2 x < evalPL L1 x) := by
    have hdiff : ContinuousOn (fun x ↦ evalPL L2 x - evalPL L1 x) (Ioo (xs iL) (xs iR)) :=
      ((continuous_evalPL hL2_sorted).sub (continuous_evalPL hL1_sorted)).continuousOn
    rcases lt_or_gt_of_ne hmid_ne with hlt | hgt
    · left
      intro x hx1 hx2
      by_contra hnot
      have hle : evalPL L2 x ≤ evalPL L1 x := le_of_not_gt hnot
      have h0 : (0 : ℝ) ∈ Icc (evalPL L2 x - evalPL L1 x) (evalPL L2 xm - evalPL L1 xm) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value
        (a := x) (b := xm) ⟨hx1, hx2⟩ hxm_mem hdiff h0
      exact hdisj_int c hc.1 hc.2 (by dsimp at hce; linarith)
    · right
      intro x hx1 hx2
      by_contra hnot
      have hle : evalPL L1 x ≤ evalPL L2 x := le_of_not_gt hnot
      have h0 : (0 : ℝ) ∈ Icc (evalPL L2 xm - evalPL L1 xm) (evalPL L2 x - evalPL L1 x) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨c, hc, hce⟩ := isPreconnected_Ioo.intermediate_value
        (a := xm) (b := x) hxm_mem ⟨hx1, hx2⟩ hdiff h0
      exact hdisj_int c hc.1 hc.2 (by dsimp at hce; linarith)
  have hbdy_eq := boundary_eq_union_chains hk_pos hk_lt hrot_k hrev_nk hfwd_step hbwd_step
  rcases hsign with h12 | h21
  · let C : XMonotoneChains :=
      { floor := L1, ceil := L2, floor_two_le := by omega, ceil_two_le := by omega,
        floor_sorted := hL1_sorted, ceil_sorted := hL2_sorted,
        left_eq := by rw [hL1_head, hL2_head], right_eq := by rw [hL1_last, hL2_last],
        floor_lt_ceil := fun x hx1 hx2 ↦
          h12 x (by simpa [hL1_head] using hx1) (by simpa [hL1_last] using hx2) }
    have hbC : P.toPolygon.boundary ℝ = C.toSimplePolygon.toPolygon.boundary ℝ := by
      rw [C.toSimplePolygon_boundary, hbdy_eq]
      have hxL : C.xL = P.toPolygon iL 0 := by
        simp [C, XMonotoneChains.xL_eq, C.leftPt_eq_floor_head, hL1_head]
      have hxR : C.xR = P.toPolygon iR 0 := by
        simp [C, XMonotoneChains.xR_eq, C.rightPt_eq_floor_getLast, hL1_last]
      simp only [hxL, hxR]; rfl
    refine ⟨C, hbC, ?_, by simp [C, hL1_len, hL2_len]; omega⟩
    rw [polygonRegion_eq_filledHull, hbC, ← polygonRegion_eq_filledHull,
      C.polygonRegion_toSimplePolygon]
  · let C : XMonotoneChains :=
      { floor := L2, ceil := L1, floor_two_le := by omega, ceil_two_le := by omega,
        floor_sorted := hL2_sorted, ceil_sorted := hL1_sorted,
        left_eq := by rw [hL2_head, hL1_head], right_eq := by rw [hL2_last, hL1_last],
        floor_lt_ceil := fun x hx1 hx2 ↦
          h21 x (by simpa [hL2_head] using hx1) (by simpa [hL2_last] using hx2) }
    have hbC : P.toPolygon.boundary ℝ = C.toSimplePolygon.toPolygon.boundary ℝ := by
      rw [C.toSimplePolygon_boundary, hbdy_eq]
      have hxL : C.xL = P.toPolygon iL 0 := by
        simp [C, XMonotoneChains.xL_eq, C.leftPt_eq_floor_head, hL2_head]
      have hxR : C.xR = P.toPolygon iR 0 := by
        simp [C, XMonotoneChains.xR_eq, C.rightPt_eq_floor_getLast, hL2_last]
      ext p; simp only [hxL, hxR, mem_ofPred_eq]; tauto
    refine ⟨C, hbC, ?_, by simp [C, hL1_len, hL2_len]; omega⟩
    rw [polygonRegion_eq_filledHull, hbC, ← polygonRegion_eq_filledHull,
      C.polygonRegion_toSimplePolygon]

/-! ### Canonical Floor/Ceiling Accessors and Blocking Predicates -/

/-- The canonical floor/ceiling chain decomposition of an `$x$-monotone` simple polygon `P`. -/
noncomputable def chainsOf (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) : XMonotoneChains :=
  (exists_chains_of_isXMonotone P hM).choose

theorem chainsOf_boundary (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) :
    P.toPolygon.boundary ℝ = (chainsOf P hM).toSimplePolygon.toPolygon.boundary ℝ :=
  (exists_chains_of_isXMonotone P hM).choose_spec.1

theorem chainsOf_region (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) :
    polygonRegion P = (chainsOf P hM).region :=
  (exists_chains_of_isXMonotone P hM).choose_spec.2.1

theorem chainsOf_numVertices (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) :
    (chainsOf P hM).floor.length + (chainsOf P hM).ceil.length - 2 = P.numVertices :=
  (exists_chains_of_isXMonotone P hM).choose_spec.2.2

/-- A point `p` lies on the **ceiling** of an `$x$-monotone` polygon `P` (Section 1.2). -/
def IsCeilingPoint (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (chainsOf P hM).xL ≤ p 0 ∧ p 0 ≤ (chainsOf P hM).xR ∧ p 1 = (chainsOf P hM).ceilFun (p 0)

theorem isCeilingPoint_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (p : EuclideanSpace ℝ (Fin 2)) :
    IsCeilingPoint P hM p ↔
      (chainsOf P hM).xL ≤ p 0 ∧ p 0 ≤ (chainsOf P hM).xR ∧
        p 1 = (chainsOf P hM).ceilFun (p 0) := by
  rfl

/-- A point `p` lies on the **floor** of an `$x$-monotone` polygon `P` (Section 1.2). -/
def IsFloorPoint (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (chainsOf P hM).xL ≤ p 0 ∧ p 0 ≤ (chainsOf P hM).xR ∧ p 1 = (chainsOf P hM).floorFun (p 0)

theorem isFloorPoint_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (p : EuclideanSpace ℝ (Fin 2)) :
    IsFloorPoint P hM p ↔
      (chainsOf P hM).xL ≤ p 0 ∧ p 0 ≤ (chainsOf P hM).xR ∧
        p 1 = (chainsOf P hM).floorFun (p 0) := by
  rfl

/-- The **floor blocks** `g` from seeing `q` (Section 2.1): `g 0 < q 0` and some interior point of
the segment `overline{gq}` lies strictly below the floor of `P`. -/
def BlockedByFloor (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (g q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  g 0 < q 0 ∧ ∃ t ∈ Ioo (g 0) (q 0), lineHeight g q t < (chainsOf P hM).floorFun t

theorem blockedByFloor_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (g q : EuclideanSpace ℝ (Fin 2)) :
    BlockedByFloor P hM g q ↔
      g 0 < q 0 ∧ ∃ t ∈ Ioo (g 0) (q 0), lineHeight g q t < (chainsOf P hM).floorFun t := by rfl

/-- The **ceiling blocks** `g` from seeing `q` (Section 2.1): `g 0 < q 0` and some interior point
of the segment `overline{gq}` lies strictly above the ceiling of `P`. -/
def BlockedByCeiling (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (g q : EuclideanSpace ℝ (Fin 2)) : Prop :=
  g 0 < q 0 ∧ ∃ t ∈ Ioo (g 0) (q 0), (chainsOf P hM).ceilFun t < lineHeight g q t

theorem blockedByCeiling_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (g q : EuclideanSpace ℝ (Fin 2)) :
    BlockedByCeiling P hM g q ↔
      g 0 < q 0 ∧ ∃ t ∈ Ioo (g 0) (q 0), (chainsOf P hM).ceilFun t < lineHeight g q t := by rfl

/-- A finite guard set `G ⊆ P` guards the **entire ceiling** of `P`. -/
def IsCeilingGuardCover (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (G : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p, IsCeilingPoint P hM p → ∃ g ∈ G, HalfSees P g p

theorem isCeilingGuardCover_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (G : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsCeilingGuardCover P hM G ↔
      (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p, IsCeilingPoint P hM p → ∃ g ∈ G, HalfSees P g p := by
  rfl

/-- A finite guard set `G ⊆ P` guards the **entire floor** of `P`. -/
def IsFloorGuardCover (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (G : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p, IsFloorPoint P hM p → ∃ g ∈ G, HalfSees P g p

theorem isFloorGuardCover_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (hM : IsXMonotone P) (G : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsFloorGuardCover P hM G ↔
      (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p, IsFloorPoint P hM p → ∃ g ∈ G, HalfSees P g p := by
  rfl

/-- A finite guard set `G ⊆ P` guards the **entire boundary** of `P`. -/
def IsBoundaryGuardCover (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (G : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p ∈ P.toPolygon.boundary ℝ, ∃ g ∈ G, HalfSees P g p

theorem isBoundaryGuardCover_iff (P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2)))
    (G : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryGuardCover P G ↔
      (∀ g ∈ G, g ∈ polygonRegion P) ∧ ∀ p ∈ P.toPolygon.boundary ℝ, ∃ g ∈ G, HalfSees P g p := by
  rfl

/-! ### Analytic and Vertex Characterizations of Half-Guard Visibility -/

/-- Analytic characterization of half-guard visibility on an `$x$-monotone` polygon:
for `p, q ∈ polygonRegion P`, `p` sees `q` iff `p 0 ≤ q 0` and (when `p 0 < q 0`) the segment lies
between the floor and ceiling everywhere on `(p 0, q 0)`. -/
theorem halfSees_iff_region_bounds
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ polygonRegion P) (hq : q ∈ polygonRegion P) :
    HalfSees P p q ↔ p 0 ≤ q 0 ∧
      (p 0 < q 0 → ∀ t ∈ Ioo (p 0) (q 0),
        (chainsOf P hM).floorFun t ≤ lineHeight p q t ∧
        lineHeight p q t ≤ (chainsOf P hM).ceilFun t) := by
  have hreg := chainsOf_region P hM
  rw [halfSees_iff]
  rw [hreg, XMonotoneChains.mem_region_iff] at hp hq
  constructor
  · rintro ⟨-, -, hle, hseg⟩
    refine ⟨hle, fun hlt t ⟨ht1, ht2⟩ ↦ ?_⟩
    have hmem : mkPlane t (lineHeight p q t) ∈ segment ℝ p q :=
      (mem_segment_iff_lineHeight hlt).mpr ⟨⟨ht1.le, ht2.le⟩, rfl⟩
    have hr := hseg hmem
    rw [hreg, XMonotoneChains.mem_region_iff] at hr
    exact ⟨hr.2.2.1, hr.2.2.2⟩
  · rintro ⟨hle, hbound⟩
    refine ⟨by rw [hreg, XMonotoneChains.mem_region_iff]; exact hp,
      by rw [hreg, XMonotoneChains.mem_region_iff]; exact hq, hle, ?_⟩
    intro r hr
    rw [hreg, XMonotoneChains.mem_region_iff]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rcases hr with ⟨a, b, ha, hb, hab, rfl⟩
      have hx : (a • p + b • q) 0 = p 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← heq]
        calc a * p 0 + b * p 0 = (a + b) * p 0 := by ring
          _ = p 0 := by rw [hab, one_mul]
      have hy : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
      refine ⟨by rw [hx]; exact hp.1, by rw [hx]; exact hp.2.1, ?_, ?_⟩
      · rw [hx, hy]
        have hq1 : (chainsOf P hM).floorFun (p 0) ≤ q 1 := by rw [heq]; exact hq.2.2.1
        calc (chainsOf P hM).floorFun (p 0)
            = (a + b) * (chainsOf P hM).floorFun (p 0) := by rw [hab, one_mul]
          _ = a * (chainsOf P hM).floorFun (p 0) + b * (chainsOf P hM).floorFun (p 0) := by ring
          _ ≤ a * p 1 + b * q 1 := add_le_add (mul_le_mul_of_nonneg_left hp.2.2.1 ha)
              (mul_le_mul_of_nonneg_left hq1 hb)
      · rw [hx, hy]
        have hq2 : q 1 ≤ (chainsOf P hM).ceilFun (p 0) := by rw [heq]; exact hq.2.2.2
        calc a * p 1 + b * q 1
            ≤ a * (chainsOf P hM).ceilFun (p 0) + b * (chainsOf P hM).ceilFun (p 0) :=
              add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha) (mul_le_mul_of_nonneg_left hq2 hb)
          _ = (a + b) * (chainsOf P hM).ceilFun (p 0) := by ring
          _ = (chainsOf P hM).ceilFun (p 0) := by rw [hab, one_mul]
    · obtain ⟨⟨hr1, hr2⟩, hry⟩ := (mem_segment_iff_lineHeight hlt).mp hr
      refine ⟨hp.1.trans hr1, hr2.trans hq.2.1, ?_, ?_⟩
      · rcases eq_or_lt_of_le hr1 with h1 | h1
        · rw [hry, ← h1, lineHeight_left]; exact hp.2.2.1
        · rcases eq_or_lt_of_le hr2 with h2 | h2
          · rw [hry, h2, lineHeight_right hlt.ne]; exact hq.2.2.1
          · rw [hry]; exact (hbound hlt (r 0) ⟨h1, h2⟩).1
      · rcases eq_or_lt_of_le hr1 with h1 | h1
        · rw [hry, ← h1, lineHeight_left]; exact hp.2.2.2
        · rcases eq_or_lt_of_le hr2 with h2 | h2
          · rw [hry, h2, lineHeight_right hlt.ne]; exact hq.2.2.2
          · rw [hry]; exact (hbound hlt (r 0) ⟨h1, h2⟩).2

theorem halfSees_iff_not_blocked
    {P : TauCeti.SimplePolygon ℝ (EuclideanSpace ℝ (Fin 2))} (hM : IsXMonotone P)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ polygonRegion P) (hq : q ∈ polygonRegion P) :
    HalfSees P p q ↔ p 0 ≤ q 0 ∧ ¬ BlockedByFloor P hM p q ∧ ¬ BlockedByCeiling P hM p q := by
  rw [halfSees_iff_region_bounds hM hp hq, blockedByFloor_iff, blockedByCeiling_iff]
  simp only [not_and, not_exists, not_lt]
  constructor
  · rintro ⟨hle, hb⟩
    exact ⟨hle, fun hlt t ht ↦ (hb hlt t ht).1, fun hlt t ht ↦ (hb hlt t ht).2⟩
  · rintro ⟨hle, hf, hc⟩
    exact ⟨hle, fun hlt t ht ↦ ⟨hf hlt t ht, hc hlt t ht⟩⟩

private theorem evalPL_le_affine_of_vertices {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length)
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) {m c a b : ℝ}
    (ha : (pts.head (List.ne_nil_of_length_pos (by omega))).1 ≤ a)
    (hb : b ≤ (pts.getLast (List.ne_nil_of_length_pos (by omega))).1)
    (hfa : evalPL pts a ≤ m * a + c) (hfb : evalPL pts b ≤ m * b + c)
    (hv : ∀ v ∈ pts, a < v.1 → v.1 < b → v.2 ≤ m * v.1 + c) :
    ∀ t ∈ Icc a b, evalPL pts t ≤ m * t + c := by
  intro t ⟨ht1, ht2⟩
  obtain ⟨i, hi, hi1, hi2⟩ := exists_edge_of_mem_Icc h2 hs (ha.trans ht1) (ht2.trans hb)
  set xL := max a pts[i].1
  set xR := min b pts[i + 1].1
  have hxt1 : xL ≤ t := max_le ht1 hi1
  have hxt2 : t ≤ xR := le_min ht2 hi2
  have hLR : xL ≤ xR := hxt1.trans hxt2
  have hfxL : evalPL pts xL ≤ m * xL + c := by
    dsimp only [xL]
    rcases le_total a pts[i].1 with hle | hle
    · rw [max_eq_right hle]
      change evalPLField pts pts[i].1 ≤ _
      rw [evalPLField_mem hs (List.getElem_mem _)]
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq]
        change evalPLField pts a ≤ m * a + c at hfa
        have hv0 : evalPLField pts pts[i].1 = pts[i].2 := evalPLField_mem hs (List.getElem_mem _)
        rw [← heq] at hv0
        linarith
      · rcases eq_or_lt_of_le (hLR.trans (min_le_left b _)) with heq2 | hlt2
        · dsimp only [xL] at heq2; rw [max_eq_right hle] at heq2
          change evalPLField pts b ≤ m * b + c at hfb
          have hv0 : evalPLField pts pts[i].1 = pts[i].2 := evalPLField_mem hs (List.getElem_mem _)
          rw [heq2] at hv0 ⊢
          linarith
        · dsimp only [xL] at hlt2; rw [max_eq_right hle] at hlt2
          exact hv pts[i] (List.getElem_mem _) hlt hlt2
    · rw [max_eq_left hle]; exact hfa
  have hfxR : evalPL pts xR ≤ m * xR + c := by
    dsimp only [xR]
    rcases le_total b pts[i + 1].1 with hle | hle
    · rw [min_eq_left hle]; exact hfb
    · rw [min_eq_right hle]
      change evalPLField pts pts[i + 1].1 ≤ _
      rw [evalPLField_mem hs (List.getElem_mem _)]
      rcases eq_or_lt_of_le hle with heq | hlt
      · change evalPLField pts b ≤ m * b + c at hfb
        have hv0 : evalPLField pts pts[i + 1].1 = pts[i + 1].2 :=
          evalPLField_mem hs (List.getElem_mem _)
        rw [heq] at hv0 ⊢
        linarith
      · rcases eq_or_lt_of_le ((le_max_left a _).trans hLR) with heq1 | hlt1
        · dsimp only [xR] at heq1; rw [min_eq_right hle] at heq1
          change evalPLField pts a ≤ m * a + c at hfa
          have hv0 : evalPLField pts pts[i + 1].1 = pts[i + 1].2 :=
            evalPLField_mem hs (List.getElem_mem _)
          rw [← heq1] at hv0 ⊢
          linarith
        · dsimp only [xR] at hlt1; rw [min_eq_right hle] at hlt1
          exact hv pts[i + 1] (List.getElem_mem _) hlt1 hlt
  rcases eq_or_lt_of_le hLR with heq | hlt
  · have hteq : t = xL := le_antisymm (hxt2.trans heq.symm.le) hxt1
    rwa [hteq]
  · have hed : pts[i].1 < pts[i + 1].1 := pairwise_lt_getElem hs (by omega) hi (by omega)
    have hd : pts[i + 1].1 - pts[i].1 ≠ 0 := sub_ne_zero.mpr hed.ne'
    have hlin : ∀ u, xL ≤ u → u ≤ xR →
        evalPL pts u = pts[i].2 +
          (pts[i + 1].2 - pts[i].2) * ((u - pts[i].1) / (pts[i + 1].1 - pts[i].1)) :=
      fun u hu1 hu2 ↦
        evalPLField_on_edge hs hi ((le_max_right _ _).trans hu1) (hu2.trans (min_le_right _ _))
    set lam := (t - xL) / (xR - xL)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hxt1) (sub_pos.mpr hlt).le
    have hlam1 : lam ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hxt2 xL)
    have ht_conv : t = (1 - lam) * xL + lam * xR := by
      have hne : xR - xL ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp [lam]; field_simp; ring
    have hev_t : evalPL pts t = (1 - lam) * evalPL pts xL + lam * evalPL pts xR := by
      rw [hlin t hxt1 hxt2, hlin xL le_rfl hLR, hlin xR hLR le_rfl, ht_conv]
      field_simp; ring
    rw [hev_t, ht_conv]
    nlinarith

private theorem affine_le_evalPL_of_vertices {pts : List (ℝ × ℝ)} (h2 : 2 ≤ pts.length)
    (hs : pts.Pairwise (fun a b ↦ a.1 < b.1)) {m c a b : ℝ}
    (ha : (pts.head (List.ne_nil_of_length_pos (by omega))).1 ≤ a)
    (hb : b ≤ (pts.getLast (List.ne_nil_of_length_pos (by omega))).1)
    (hfa : m * a + c ≤ evalPL pts a) (hfb : m * b + c ≤ evalPL pts b)
    (hv : ∀ v ∈ pts, a < v.1 → v.1 < b → m * v.1 + c ≤ v.2) :
    ∀ t ∈ Icc a b, m * t + c ≤ evalPL pts t := by
  let pts' := pts.map fun p ↦ (p.1, -p.2)
  have hmap : ∀ (l : List (ℝ × ℝ)) (x : ℝ), evalPL (l.map fun p ↦ (p.1, -p.2)) x = -evalPL l x := by
    intro l x
    induction l with
    | nil => simp [evalPLField_nil]
    | cons p tl ih =>
      match tl with
      | [] => simp [evalPLField_singleton]
      | q :: rest =>
        simp only [List.map_cons, evalPLField_cons_cons]
        split_ifs
        · ring
        · simpa using ih
  have h := evalPL_le_affine_of_vertices (pts := pts') (by simpa [pts'] using h2)
    (by rw [List.pairwise_map]; exact hs) (m := -m) (c := -c) (a := a) (b := b)
    (by simpa [pts', List.head_map] using ha) (by simpa [pts', List.getLast_map] using hb)
    (by rw [hmap]; linarith) (by rw [hmap]; linarith)
    (by
      intro v hv' h1 h2'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
      have := hv w hw h1 h2'
      linarith)
  intro t ht
  have := h t ht
  rw [hmap] at this
  linarith

/-- **Vertex characterization of visibility**: for `p, q ∈ C.region` with `p 0 < q 0`, `p` sees `q`
in `C.toSimplePolygon` iff no intermediate floor vertex lies strictly above `lineHeight p q` and no
intermediate ceiling vertex lies strictly below `lineHeight p q`. -/
theorem halfSees_iff_vertices (C : XMonotoneChains) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ C.region) (hq : q ∈ C.region) (hlt : p 0 < q 0) :
    HalfSees C.toSimplePolygon p q ↔
      (∀ v ∈ C.floor, p 0 < v.1 → v.1 < q 0 → v.2 ≤ lineHeight p q v.1) ∧
      (∀ u ∈ C.ceil, p 0 < u.1 → u.1 < q 0 → lineHeight p q u.1 ≤ u.2) := by
  have hM := C.toSimplePolygon_isXMonotone
  have hreg := C.polygonRegion_toSimplePolygon
  have hb := chainsOf_boundary C.toSimplePolygon hM
  obtain ⟨hxL, hxR, hf_eq, hc_eq⟩ := chains_eq_functions_of_boundary_eq hb
  rw [halfSees_iff_region_bounds hM (by rw [hreg]; exact hp) (by rw [hreg]; exact hq)]
  rw [C.mem_region_iff] at hp hq
  set m := (q 1 - p 1) / (q 0 - p 0)
  set c := p 1 - m * p 0
  have hlh : ∀ t, lineHeight p q t = m * t + c := fun t ↦ by
    simp only [lineHeight_eq, m, c]; ring
  constructor
  · rintro ⟨-, hbnd⟩
    constructor
    · intro v hv h1 h2
      have htx : v.1 ∈ Icc C.xL C.xR := ⟨hp.1.trans h1.le, h2.le.trans hq.2.1⟩
      have h1' := (hbnd hlt v.1 ⟨h1, h2⟩).1
      rw [← hf_eq v.1 htx, C.floorFun_mem hv] at h1'
      exact h1'
    · intro u hu h1 h2
      have htx : u.1 ∈ Icc C.xL C.xR := ⟨hp.1.trans h1.le, h2.le.trans hq.2.1⟩
      have h2' := (hbnd hlt u.1 ⟨h1, h2⟩).2
      rw [← hc_eq u.1 htx, C.ceilFun_mem hu] at h2'
      exact h2'
  · rintro ⟨hfv, hcv⟩
    refine ⟨hlt.le, fun _ t ⟨ht1, ht2⟩ ↦ ?_⟩
    have htx : t ∈ Icc C.xL C.xR := ⟨hp.1.trans ht1.le, ht2.le.trans hq.2.1⟩
    rw [← hf_eq t htx, ← hc_eq t htx, hlh t]
    refine ⟨?_, ?_⟩
    · exact evalPL_le_affine_of_vertices C.floor_two_le C.floor_sorted
        (by rw [← C.leftPt_eq_floor_head]; exact hp.1)
        (by rw [← C.rightPt_eq_floor_getLast]; exact hq.2.1)
        (by rw [← hlh, lineHeight_left]; exact hp.2.2.1)
        (by rw [← hlh, lineHeight_right hlt.ne]; exact hq.2.2.1)
        (fun v hv h1 h2 ↦ by rw [← hlh]; exact hfv v hv h1 h2) t ⟨ht1.le, ht2.le⟩
    · exact affine_le_evalPL_of_vertices C.ceil_two_le C.ceil_sorted
        (by rw [← C.leftPt_eq_ceil_head]; exact hp.1)
        (by rw [← C.rightPt_eq_ceil_getLast]; exact hq.2.1)
        (by rw [← hlh, lineHeight_left]; exact hp.2.2.2)
        (by rw [← hlh, lineHeight_right hlt.ne]; exact hq.2.2.2)
        (fun u hu h1 h2 ↦ by rw [← hlh]; exact hcv u hu h1 h2) t ⟨ht1.le, ht2.le⟩

end Papers.arxiv_2204_13143
