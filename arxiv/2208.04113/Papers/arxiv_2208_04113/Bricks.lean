module

/- Source paper attribution (adapted work):
   Adapted from: Béla Jónás, "Distribution of rooks on a chess-board representing a Latin
   square partitioned by a subsystem (Part 1.)", arXiv:2208.04113 (v1),
   https://arxiv.org/abs/2208.04113 (Ann. Univ. Sci. Budapest. Sect. Math. 65 (2022), 43-68).
   Copyright (c) 2022 Béla Jónás, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the preprint; no
   endorsement by the original author is implied.
-/

public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2208_04113.SuperCube

/-!
# Hamming Bricks, Partition Spheres, and the Rook Distribution Theorem

Product subsystems and visible Hamming bricks (`Brick d n`) on `Fin d → Fin n`, set-to-cell and
set-to-set minimum Hamming distances (`cellSetDist`, `brickSphere`, `cellSetPairDist`),
complement-flip partitions (`Brick.flip`, `Brick.finpartition`), remote mates and auxiliary bricks,
and the rook Distribution, Deflection, and Main Theorems on `LatinSuperCube d n`.

## Main declarations

- `cellSetDist`, `brickSphere`, `cellSetPairDist`: minimum Hamming distances and spheres.
- `Brick`, `Brick.cells`, `Brick.edge`, `Brick.volume`, `Brick.orthArea`, `Brick.IsVisible`,
  `Brick.origin`, `Brick.permute`, `Brick.IsNonDegenerate`: product subsystems, visible bricks,
  origin cuboids, layer permutations, and closed-form brick distances.
- `Brick.IsReal`, `Brick.flip`, `Brick.properAxes`, `Brick.finpartition`, `Brick.remoteMate`,
  `Brick.IsRemote`, `Brick.IsRemoteCouple`, `Brick.auxiliary`, `Brick.spanAxis`, `Brick.IsNBrick`,
  `Brick.IsNSqBrick`, `Brick.ofSubspace`: real bricks, flip partitions, spheres, and auxiliaries.
- `LatinSuperCube.natCast_mul_card_rooks_inter_flip`, `LatinSuperCube.card_rooks_inter_flip_eq`,
  `LatinSuperCube.density`, `LatinSuperCube.HasStandardDensity`, `LatinSuperCube.deflection`,
  `LatinSuperCube.deflection_flip`, `LatinSuperCube.not_hasStandardDensity_of_prime_of_isReal`:
  Distribution, Deflection, and Main Theorems and prime-order standard-density exclusion.

## Source correspondence

Formalizes Section 4 Part 1 ("Hamming Bricks", items 4.1–4.23, lines 206–421) of Béla Jónás,
*Distribution of rooks on a chess-board representing a Latin square partitioned by a subsystem
(Part 1.)*, `arXiv:2208.04113v1`:
- Definition 4.1, Remark 4.2, and origin permutations (lines 208–220): `Brick`, `Brick.IsVisible`,
  `Brick.isVisible_iff_sides_eq_Icc`, `Brick.origin`, `Brick.isVisible_origin`, `Brick.permute`,
  `Brick.card_rooks_inter_permuteLayers_permute`, `Brick.exists_permute_eq_origin`.
- Definitions 4.3–4.5 (lines 222–269): `cellSetDist`, `cellSetDist_pos_iff`, `brickSphere`,
  `brickSphere_zero`, `cellSetPairDist`, `cellSetPairDist_eq_zero_iff`.
- Definition 4.6, Remark 4.7, Remark 4.8 (lines 272–296): `Brick.IsReal`,
  `Brick.flip`, `Brick.edge_flip`, `Brick.properAxes`, `Brick.brickSphere_cells_eq_biUnion_flip`,
  `Brick.finpartition`, `Brick.finpartition_flip`.
- Definitions 4.10–4.15, Remarks 4.14 and 4.16 (lines 298–339): `Brick.remoteMate`,
  `Brick.IsRemote`, `Brick.IsRemoteCouple`, `Brick.volume`, `Brick.orthArea`, `Brick.auxiliary`,
  `Brick.spanAxis`, `Brick.IsNBrick`, `Brick.IsNSqBrick`, `Brick.isNBrick_iff_not_isReal`,
  `Brick.ofSubspace`, `LatinSuperCube.card_rooks_inter_of_edge_eq`.
- Theorem 4.17 (`\label{theo2.17}`, lines 346–380):
  `LatinSuperCube.natCast_mul_card_rooks_inter_flip`, `LatinSuperCube.card_rooks_inter_flip_eq`,
  `LatinSuperCube.card_rooks_inter_flip_eq_sub`,
  `LatinSuperCube.pow_neg_one_mul_volume_div_sub_card_rooks`.
- Definitions 4.18–4.20, Theorems 4.21 and 4.22, Corollary 4.23
  (lines 382–421): `LatinSuperCube.density`, `LatinSuperCube.HasStandardDensity`,
  `LatinSuperCube.deflection`, `LatinSuperCube.hasStandardDensity_iff_deflection_eq_zero`,
  `LatinSuperCube.card_rooks_inter_flip_eq_sub_deflection`, `LatinSuperCube.deflection_flip`,
  `LatinSuperCube.deflection_ne_zero_of_prime_of_isReal`,
  `LatinSuperCube.not_hasStandardDensity_of_prime_of_isReal`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_04113

/-! ### Cell-set Hamming distance, spheres, and pair distance -/

section CellSetDistances
variable {d n : ℕ}

/-- Minimum Hamming distance `min {hammingDist x c | x ∈ X}` from a nonempty cell set `X` to `c`. -/
def cellSetDist (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (c : Fin d → Fin n) : ℕ :=
  (X.image fun x ↦ hammingDist x c).min' (hX.image _)
lemma cellSetDist_def (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (c : Fin d → Fin n) :
    cellSetDist X hX c = (X.image fun x ↦ hammingDist x c).min' (hX.image _) := rfl
/-- For every cell `x ∈ X`, `cellSetDist X hX c ≤ hammingDist x c`. -/
theorem cellSetDist_le_of_mem {X : Finset (Fin d → Fin n)} (hX : X.Nonempty) {x : Fin d → Fin n}
    (hx : x ∈ X) (c : Fin d → Fin n) : cellSetDist X hX c ≤ hammingDist x c :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx)
/-- There exists a cell `x ∈ X` achieving `hammingDist x c = cellSetDist X hX c`. -/
theorem exists_mem_hammingDist_eq_cellSetDist (X : Finset (Fin d → Fin n)) (hX : X.Nonempty)
    (c : Fin d → Fin n) : ∃ x ∈ X, hammingDist x c = cellSetDist X hX c :=
  Finset.mem_image.mp (Finset.min'_mem (X.image fun x ↦ hammingDist x c) (hX.image _))
/-- `k ≤ cellSetDist X hX c` holds iff `k ≤ hammingDist x c` for every `x ∈ X`. -/
theorem le_cellSetDist_iff {X : Finset (Fin d → Fin n)} {hX : X.Nonempty} {c : Fin d → Fin n}
    {k : ℕ} : k ≤ cellSetDist X hX c ↔ ∀ x ∈ X, k ≤ hammingDist x c := by
  rw [cellSetDist_def, Finset.le_min'_iff]; simp
/-- The Hamming distance from any nonempty cell set `X` in `Fin d → Fin n` to `c` is at most `d`. -/
theorem cellSetDist_le_dim (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (c : Fin d → Fin n) :
    cellSetDist X hX c ≤ d := (cellSetDist_le_of_mem hX hX.choose_spec c).trans
  (by simpa using hammingDist_le_card_fintype (x := hX.choose) (y := c))
@[simp, grind =] theorem cellSetDist_eq_zero_iff {X : Finset (Fin d → Fin n)} {hX : X.Nonempty}
    {c : Fin d → Fin n} : cellSetDist X hX c = 0 ↔ c ∈ X := by
  refine ⟨fun h ↦ ?_, fun hc ↦ Nat.eq_zero_of_le_zero
    ((cellSetDist_le_of_mem hX hc c).trans (by simp))⟩
  obtain ⟨x, hx, hxc⟩ := exists_mem_hammingDist_eq_cellSetDist X hX c
  exact (hammingDist_eq_zero.mp (hxc.trans h)) ▸ hx
/-- `0 < cellSetDist X hX c` holds if and only if `c ∉ X`. -/
theorem cellSetDist_pos_iff {X : Finset (Fin d → Fin n)} {hX : X.Nonempty} {c : Fin d → Fin n} :
    0 < cellSetDist X hX c ↔ c ∉ X := Nat.pos_iff_ne_zero.trans (not_congr cellSetDist_eq_zero_iff)

/-- Hamming sphere `{c : Fin d → Fin n | cellSetDist X hX c = r}` of radius `r` around `X`. -/
def brickSphere (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (r : ℕ) : Finset (Fin d → Fin n) :=
  Finset.univ.filter fun c ↦ cellSetDist X hX c = r
lemma brickSphere_def (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) (r : ℕ) :
    brickSphere X hX r = Finset.univ.filter fun c ↦ cellSetDist X hX c = r := rfl
@[simp, grind =] lemma mem_brickSphere_iff {X : Finset (Fin d → Fin n)} {hX : X.Nonempty} {r : ℕ}
    {c : Fin d → Fin n} : c ∈ brickSphere X hX r ↔ cellSetDist X hX c = r := by
  simp [brickSphere_def]
@[simp] theorem brickSphere_zero (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) :
    brickSphere X hX 0 = X := by ext c; simp
/-- Every Hamming sphere of radius `r > d` in `Fin d → Fin n` is empty. -/
theorem brickSphere_eq_empty_of_gt (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) {r : ℕ}
    (hr : d < r) : brickSphere X hX r = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
  have := cellSetDist_le_dim X hX c; rw [mem_brickSphere_iff] at hc; omega
/-- Hamming spheres around `X` of distinct radii `r₁ ≠ r₂` are disjoint. -/
theorem disjoint_brickSphere_of_ne (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) {r₁ r₂ : ℕ}
    (h : r₁ ≠ r₂) : Disjoint (brickSphere X hX r₁) (brickSphere X hX r₂) :=
  Finset.disjoint_left.mpr fun _ hc₁ hc₂ ↦
    h ((mem_brickSphere_iff.mp hc₁).symm.trans (mem_brickSphere_iff.mp hc₂))
@[simp] theorem biUnion_range_brickSphere (X : Finset (Fin d → Fin n)) (hX : X.Nonempty) :
    (Finset.range (d + 1)).biUnion (brickSphere X hX) = Finset.univ := by
  ext c; simp only [Finset.mem_biUnion, Finset.mem_range, mem_brickSphere_iff, Finset.mem_univ,
    iff_true]; exact ⟨cellSetDist X hX c, Nat.lt_succ_of_le (cellSetDist_le_dim X hX c), rfl⟩

/-- Minimum Hamming distance `min {hammingDist x y | x ∈ T, y ∈ U}` between nonempty cell sets. -/
def cellSetPairDist (T U : Finset (Fin d → Fin n)) (hT : T.Nonempty) (hU : U.Nonempty) : ℕ :=
  ((T ×ˢ U).image fun p ↦ hammingDist p.1 p.2).min' ((hT.product hU).image _)
lemma cellSetPairDist_def (T U : Finset (Fin d → Fin n)) (hT : T.Nonempty) (hU : U.Nonempty) :
    cellSetPairDist T U hT hU =
      ((T ×ˢ U).image fun p ↦ hammingDist p.1 p.2).min' ((hT.product hU).image _) := rfl
/-- For every `x ∈ T` and `y ∈ U`, `cellSetPairDist T U hT hU ≤ hammingDist x y`. -/
theorem cellSetPairDist_le_of_mem {T U : Finset (Fin d → Fin n)} (hT : T.Nonempty) (hU : U.Nonempty)
    {x y : Fin d → Fin n} (hx : x ∈ T) (hy : y ∈ U) : cellSetPairDist T U hT hU ≤ hammingDist x y :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩)
/-- There exist `x ∈ T` and `y ∈ U` achieving `hammingDist x y = cellSetPairDist T U hT hU`. -/
theorem exists_mem_hammingDist_eq_cellSetPairDist (T U : Finset (Fin d → Fin n)) (hT : T.Nonempty)
    (hU : U.Nonempty) : ∃ x ∈ T, ∃ y ∈ U, hammingDist x y = cellSetPairDist T U hT hU := by
  obtain ⟨⟨x, y⟩, hxy, hd⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((T ×ˢ U).image fun p ↦ hammingDist p.1 p.2) ((hT.product hU).image _))
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy; exact ⟨x, hx, y, hy, hd⟩
/-- `k ≤ cellSetPairDist T U hT hU` holds iff `k ≤ hammingDist x y` for all `x ∈ T`, `y ∈ U`. -/
theorem le_cellSetPairDist_iff {T U : Finset (Fin d → Fin n)} {hT : T.Nonempty} {hU : U.Nonempty}
    {k : ℕ} : k ≤ cellSetPairDist T U hT hU ↔ ∀ x ∈ T, ∀ y ∈ U, k ≤ hammingDist x y := by
  rw [cellSetPairDist_def, Finset.le_min'_iff]
  simp only [Finset.mem_image, Finset.mem_product, forall_exists_index, and_imp, Prod.forall]
  exact ⟨fun h x hx y hy ↦ h _ x y hx hy rfl, fun h _ x y hx hy heq ↦ heq ▸ h x hx y hy⟩
/-- Minimum Hamming distance between nonempty cell sets is symmetric. -/
theorem cellSetPairDist_comm (T U : Finset (Fin d → Fin n)) (hT : T.Nonempty) (hU : U.Nonempty) :
    cellSetPairDist T U hT hU = cellSetPairDist U T hU hT := by
  apply le_antisymm <;> rw [le_cellSetPairDist_iff]
  · exact fun y hy x hx ↦ hammingDist_comm y x ▸ cellSetPairDist_le_of_mem hT hU hx hy
  · exact fun x hx y hy ↦ hammingDist_comm x y ▸ cellSetPairDist_le_of_mem hU hT hy hx
/-- For every `y ∈ U`, `cellSetPairDist T U hT hU ≤ cellSetDist T hT y`. -/
theorem cellSetPairDist_le_cellSetDist_of_mem {T U : Finset (Fin d → Fin n)} (hT : T.Nonempty)
    (hU : U.Nonempty) {y : Fin d → Fin n} (hy : y ∈ U) :
    cellSetPairDist T U hT hU ≤ cellSetDist T hT y := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_hammingDist_eq_cellSetDist T hT y
  exact hxy ▸ cellSetPairDist_le_of_mem hT hU hx hy
/-- Minimum Hamming distance between nonempty cell sets in `Fin d → Fin n` is at most `d`. -/
theorem cellSetPairDist_le_dim (T U : Finset (Fin d → Fin n)) (hT : T.Nonempty) (hU : U.Nonempty) :
    cellSetPairDist T U hT hU ≤ d :=
  (cellSetPairDist_le_of_mem hT hU hT.choose_spec hU.choose_spec).trans
    (by simpa using hammingDist_le_card_fintype (x := hT.choose) (y := hU.choose))
@[simp, grind =] theorem cellSetPairDist_eq_zero_iff {T U : Finset (Fin d → Fin n)}
    {hT : T.Nonempty} {hU : U.Nonempty} : cellSetPairDist T U hT hU = 0 ↔ (T ∩ U).Nonempty := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := exists_mem_hammingDist_eq_cellSetPairDist T U hT hU
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, (hammingDist_eq_zero.mp (hxy.trans h)) ▸ hy⟩⟩
  · obtain ⟨hxT, hxU⟩ := Finset.mem_inter.mp hx
    exact Nat.eq_zero_of_le_zero ((cellSetPairDist_le_of_mem hT hU hxT hxU).trans (by simp))
/-- Nonempty cell sets at positive minimum Hamming distance are disjoint. -/
theorem disjoint_of_cellSetPairDist_pos {T U : Finset (Fin d → Fin n)} {hT : T.Nonempty}
    {hU : U.Nonempty} (h : 0 < cellSetPairDist T U hT hU) : Disjoint T U := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cellSetPairDist_eq_zero_iff, Finset.not_nonempty_iff_eq_empty,
    ← Finset.disjoint_iff_inter_eq_empty] at h; exact h

end CellSetDistances

/-! ### Product subsystems and visible Hamming bricks -/

/-- Product subsystem (generalized Hamming brick) on `Fin d → Fin n`, specified by its coordinate
subsets `sides i : Finset (Fin n)` along each axis `i : Fin d`. -/
@[ext] structure Brick (d n : ℕ) where
  /-- Coordinate subset `E_i ⊆ Fin n` along axis `i : Fin d`. -/
  sides : Fin d → Finset (Fin n)
  deriving DecidableEq

namespace Brick

section Basic
variable {d n : ℕ}

private lemma eq_Icc_of_ordConnected {S : Finset (Fin n)} (h : S.Nonempty)
    (hconv : ∀ a ∈ S, ∀ b ∈ S, ∀ x : Fin n, a ≤ x → x ≤ b → x ∈ S) :
    S = Finset.Icc (S.min' h) (S.max' h) := by
  ext x; simp only [Finset.mem_Icc]
  exact ⟨fun hx ↦ ⟨S.min'_le x hx, S.le_max' x hx⟩,
    fun ⟨h1, h2⟩ ↦ hconv _ (S.min'_mem h) _ (S.max'_mem h) x h1 h2⟩

private lemma card_Icc_fin (a b : Fin n) : (Finset.Icc a b).card = (b : ℕ) + 1 - (a : ℕ) := by
  have hmap : (Finset.Icc a b).map Fin.valEmbedding = Finset.Icc (a : ℕ) (b : ℕ) := by
    ext k; simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_Icc]
    exact ⟨fun ⟨x, hx, hxk⟩ ↦ hxk ▸ hx,
      fun ⟨h1, h2⟩ ↦ ⟨⟨k, Nat.lt_of_le_of_lt h2 b.isLt⟩, ⟨h1, h2⟩, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, hmap, Nat.card_Icc]

private lemma exists_perm_map_eq_of_card_eq {s t : Finset (Fin n)} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), s.map σ.toEmbedding = t := by
  let es : {x // x ∈ s} ≃ {y // y ∈ t} := Fintype.equivOfCardEq (by simp [h])
  let ec : {x // x ∉ s} ≃ {y // y ∉ t} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, h])
  let σ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ s)).symm.trans ((es.sumCongr ec).trans (Equiv.sumCompl (· ∈ t)))
  refine ⟨σ, Finset.ext fun y ↦ ?_⟩; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simp [σ, Equiv.sumCompl_symm_apply_of_pos hx],
    fun hy ↦ ⟨σ.symm y, by simp [σ, Equiv.sumCompl_symm_apply_of_pos hy], σ.apply_symm_apply y⟩⟩

/-- Finite cell set `{x : Fin d → Fin n | ∀ i, x i ∈ T.sides i}` of `T`. -/
def cells (T : Brick d n) : Finset (Fin d → Fin n) := Fintype.piFinset T.sides
lemma cells_def (T : Brick d n) : T.cells = Fintype.piFinset T.sides := rfl
@[simp, grind =] lemma mem_cells_iff {T : Brick d n} {x : Fin d → Fin n} :
    x ∈ T.cells ↔ ∀ i : Fin d, x i ∈ T.sides i := Fintype.mem_piFinset
/-- Length `(T.sides i).card` of the `i`-th edge of `T`. -/
def edge (T : Brick d n) (i : Fin d) : ℕ := (T.sides i).card
lemma edge_def (T : Brick d n) (i : Fin d) : T.edge i = (T.sides i).card := rfl
lemma card_sides (T : Brick d n) (i : Fin d) : (T.sides i).card = T.edge i := rfl
/-- Every edge of a brick in `Fin d → Fin n` has length at most `n`. -/
theorem edge_le (T : Brick d n) (i : Fin d) : T.edge i ≤ n := by
  simpa [edge_def] using (T.sides i).card_le_univ
/-- Volume (cell count `T.cells.card`) of a brick `T`. -/
def volume (T : Brick d n) : ℕ := T.cells.card
lemma volume_def (T : Brick d n) : T.volume = T.cells.card := rfl
@[simp] theorem card_cells (T : Brick d n) : T.cells.card = ∏ i : Fin d, T.edge i := by
  simp [cells_def, edge_def, Fintype.card_piFinset]
/-- The volume of `T` equals the product of its edge lengths `∏ i, T.edge i`. -/
theorem volume_eq_prod_edge (T : Brick d n) : T.volume = ∏ i : Fin d, T.edge i := T.card_cells
/-- Area `∏ j ∈ Finset.univ.erase i, T.edge j` of `T` orthogonal to axis `i`. -/
def orthArea (T : Brick d n) (i : Fin d) : ℕ := ∏ j ∈ Finset.univ.erase i, T.edge j
lemma orthArea_def (T : Brick d n) (i : Fin d) :
    T.orthArea i = ∏ j ∈ Finset.univ.erase i, T.edge j := rfl
/-- Multiplying the orthogonal area `T.orthArea i` by `T.edge i` recovers `T.volume`. -/
theorem orthArea_mul_edge (T : Brick d n) (i : Fin d) : T.orthArea i * T.edge i = T.volume := by
  rw [orthArea_def, volume_eq_prod_edge, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
/-- Dividing `T.volume` by a positive edge `T.edge i` recovers `T.orthArea i`. -/
theorem volume_div_edge (T : Brick d n) {i : Fin d} (h : 0 < T.edge i) :
    T.volume / T.edge i = T.orthArea i := by rw [← T.orthArea_mul_edge i, Nat.mul_div_cancel _ h]
/-- Subsystem `T` is visible when every nonempty side satisfies `max - min = T.edge i - 1`. -/
def IsVisible (T : Brick d n) : Prop := ∀ i : Fin d, ∀ h : (T.sides i).Nonempty,
  ((T.sides i).max' h : ℕ) - ((T.sides i).min' h : ℕ) = T.edge i - 1
lemma isVisible_def (T : Brick d n) : T.IsVisible = ∀ i : Fin d, ∀ h : (T.sides i).Nonempty,
    ((T.sides i).max' h : ℕ) - ((T.sides i).min' h : ℕ) = T.edge i - 1 := rfl
@[grind =] lemma isVisible_iff {T : Brick d n} :
    T.IsVisible ↔ ∀ i : Fin d, ∀ h : (T.sides i).Nonempty,
      ((T.sides i).max' h : ℕ) - ((T.sides i).min' h : ℕ) = T.edge i - 1 := Iff.rfl
/-- `T` is visible iff every nonempty side equals `Finset.Icc` from its minimum to its maximum. -/
theorem isVisible_iff_sides_eq_Icc {T : Brick d n} :
    T.IsVisible ↔ ∀ i : Fin d, ∀ h : (T.sides i).Nonempty,
      T.sides i = Finset.Icc ((T.sides i).min' h) ((T.sides i).max' h) := by
  refine forall_congr' fun i ↦ forall_congr' fun h ↦ ?_
  let a := (T.sides i).min' h; let b := (T.sides i).max' h
  have hab_val : (a : ℕ) ≤ (b : ℕ) := (T.sides i).min'_le b ((T.sides i).max'_mem h)
  have hsub : T.sides i ⊆ Finset.Icc a b :=
    fun x hx ↦ Finset.mem_Icc.mpr ⟨(T.sides i).min'_le x hx, (T.sides i).le_max' x hx⟩
  have hpos : 1 ≤ T.edge i := Finset.card_pos.mpr h
  have hIcc : (Finset.Icc a b).card = (b : ℕ) + 1 - (a : ℕ) := card_Icc_fin a b
  refine ⟨fun hvis ↦ Finset.eq_of_subset_of_card_le hsub ?_, fun heq ↦ ?_⟩
  · rw [hIcc, ← edge_def]; omega
  · have hcard := congrArg Finset.card heq; rw [← edge_def, hIcc] at hcard; omega

/-- Origin-aligned brick of requested edge lengths `e : Fin d → ℕ` (`{x | x.val < e i}`). -/
def origin (e : Fin d → ℕ) : Brick d n := ⟨fun i ↦ Finset.univ.filter fun x : Fin n ↦ x.val < e i⟩
lemma origin_def (e : Fin d → ℕ) :
    origin (n := n) e = ⟨fun i ↦ Finset.univ.filter fun x : Fin n ↦ x.val < e i⟩ := rfl
@[simp, grind =] lemma mem_sides_origin_iff {e : Fin d → ℕ} {i : Fin d} {x : Fin n} :
    x ∈ (origin (n := n) e).sides i ↔ x.val < e i := by simp [origin_def]
@[simp] theorem edge_origin (e : Fin d → ℕ) (i : Fin d) :
    (origin (n := n) e).edge i = min (e i) n := by
  have hmap : ((origin (n := n) e).sides i).map Fin.valEmbedding = Finset.range (min (e i) n) := by
    ext k; simp only [Finset.mem_map, mem_sides_origin_iff, Fin.valEmbedding_apply,
      Finset.mem_range, Nat.lt_min]
    exact ⟨fun ⟨x, hxe, hxk⟩ ↦ hxk ▸ ⟨hxe, x.isLt⟩, fun ⟨hke, hkn⟩ ↦ ⟨⟨k, hkn⟩, hke, rfl⟩⟩
  rw [edge_def, ← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]
/-- When `e i ≤ n`, the `i`-th edge of `origin e` has length `e i`. -/
theorem edge_origin_of_le {e : Fin d → ℕ} {i : Fin d} (h : e i ≤ n) :
    (origin (n := n) e).edge i = e i := by rw [edge_origin, Nat.min_eq_left h]
/-- Every origin-aligned brick `origin e` is visible. -/
theorem isVisible_origin (e : Fin d → ℕ) : (origin (n := n) e).IsVisible := by
  refine isVisible_iff_sides_eq_Icc.mpr fun i h ↦ eq_Icc_of_ordConnected h fun _ _ b hb x _ hxb ↦ ?_
  rw [mem_sides_origin_iff] at hb ⊢; exact Nat.lt_of_le_of_lt hxb hb

/-- Apply coordinatewise permutations `σ : Fin d → Equiv.Perm (Fin n)` to the sides of `T`. -/
def permute (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) : Brick d n :=
  ⟨fun i ↦ (T.sides i).map (σ i).toEmbedding⟩
lemma permute_def (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) :
    T.permute σ = ⟨fun i ↦ (T.sides i).map (σ i).toEmbedding⟩ := rfl
@[simp, grind =] lemma mem_sides_permute_iff {σ : Fin d → Equiv.Perm (Fin n)} {T : Brick d n}
    {i : Fin d} {x : Fin n} : x ∈ (T.permute σ).sides i ↔ (σ i).symm x ∈ T.sides i := by
  simp only [permute_def, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy,
    fun h ↦ ⟨(σ i).symm x, h, (σ i).apply_symm_apply x⟩⟩
/-- `x ∈ (T.permute σ).cells` holds iff `LatinSuperCube.permuteCell σ⁻¹ x ∈ T.cells`. -/
theorem mem_cells_permute_iff {σ : Fin d → Equiv.Perm (Fin n)} {T : Brick d n} {x : Fin d → Fin n} :
    x ∈ (T.permute σ).cells ↔ LatinSuperCube.permuteCell σ⁻¹ x ∈ T.cells := by
  simp [Equiv.Perm.inv_def]
@[simp] theorem edge_permute (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) (i : Fin d) :
    (T.permute σ).edge i = T.edge i := Finset.card_map _
@[simp] theorem volume_permute (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) :
    (T.permute σ).volume = T.volume := by simp [volume_eq_prod_edge]
/-- Simultaneously permuting the layers of `L` and the sides of `T` by `σ` preserves rook count. -/
theorem card_rooks_inter_permuteLayers_permute (L : LatinSuperCube d n)
    (σ : Fin d → Equiv.Perm (Fin n)) (T : Brick d n) :
    ((L.permuteLayers σ).rooks ∩ (T.permute σ).cells).card = (L.rooks ∩ T.cells).card := by
  have himg : (L.permuteLayers σ).rooks ∩ (T.permute σ).cells = (L.rooks ∩ T.cells).map
      ⟨LatinSuperCube.permuteCell σ, LatinSuperCube.permuteCell_injective σ⟩ := by
    ext x; simp only [Finset.mem_inter, LatinSuperCube.mem_rooks_permuteLayers_iff,
      mem_cells_permute_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hx ↦ ⟨_, hx, LatinSuperCube.permuteCell_apply_inv_self σ x⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
  rw [himg, Finset.card_map]
/-- Every product subsystem `T` can be permuted to the origin cuboid `origin T.edge`. -/
theorem exists_permute_eq_origin (T : Brick d n) :
    ∃ σ : Fin d → Equiv.Perm (Fin n), T.permute σ = origin T.edge := by
  have hex : ∀ i : Fin d, ∃ σi : Equiv.Perm (Fin n),
      (T.sides i).map σi.toEmbedding = (origin (n := n) T.edge).sides i := fun i ↦
    exists_perm_map_eq_of_card_eq (by rw [← edge_def, ← edge_def, edge_origin_of_le (T.edge_le i)])
  exact ⟨fun i ↦ (hex i).choose, Brick.ext (funext fun i ↦ (hex i).choose_spec)⟩

/-- A brick `T` is non-degenerate when every coordinate side `T.sides i` is nonempty. -/
def IsNonDegenerate (T : Brick d n) : Prop := ∀ i : Fin d, (T.sides i).Nonempty
lemma isNonDegenerate_def (T : Brick d n) :
    T.IsNonDegenerate = ∀ i : Fin d, (T.sides i).Nonempty := rfl
@[grind =] lemma isNonDegenerate_iff {T : Brick d n} :
    T.IsNonDegenerate ↔ ∀ i : Fin d, (T.sides i).Nonempty := Iff.rfl
/-- `T.cells` is nonempty if and only if `T` is non-degenerate. -/
theorem cells_nonempty_iff {T : Brick d n} : T.cells.Nonempty ↔ T.IsNonDegenerate :=
  ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, mem_cells_iff.mp hx i⟩,
    fun h ↦ ⟨fun i ↦ (h i).choose, mem_cells_iff.mpr fun i ↦ (h i).choose_spec⟩⟩
/-- `T` is non-degenerate if and only if every edge length satisfies `1 ≤ T.edge i`. -/
theorem isNonDegenerate_iff_one_le_edge {T : Brick d n} :
    T.IsNonDegenerate ↔ ∀ i : Fin d, 1 ≤ T.edge i := forall_congr' fun _ ↦ Finset.card_pos.symm

/-- Closed-form Hamming distance from a nonempty brick `T` to `c`: `|{i | c i ∉ T.sides i}|`. -/
theorem cellSetDist_cells (T : Brick d n) (hT : T.cells.Nonempty) (c : Fin d → Fin n) :
    cellSetDist T.cells hT c = (Finset.univ.filter fun i : Fin d ↦ c i ∉ T.sides i).card := by
  apply le_antisymm
  · have ⟨x₀, hx₀⟩ := hT; let x : Fin d → Fin n := fun i ↦ if c i ∈ T.sides i then c i else x₀ i
    have hx : x ∈ T.cells := mem_cells_iff.mpr fun i ↦ by
      by_cases hci : c i ∈ T.sides i <;> simp [x, hci, mem_cells_iff.mp hx₀ i]
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ x i ≠ c i) =
        Finset.univ.filter fun i : Fin d ↦ c i ∉ T.sides i := Finset.ext fun i ↦ by
      by_cases hci : c i ∈ T.sides i
      · simp [x, hci]
      · simp [x, hci, show x₀ i ≠ c i from fun heq ↦ hci (heq ▸ mem_cells_iff.mp hx₀ i)]
    exact (cellSetDist_le_of_mem hT hx c).trans_eq (by rw [hammingDist, hfilt])
  · rw [le_cellSetDist_iff]; intro x hx; refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun hxc ↦ hi (hxc ▸ mem_cells_iff.mp hx i)
/-- Closed-form Hamming distance between nonempty bricks `T` and `U`: number of disjoint axes. -/
theorem cellSetPairDist_cells (T U : Brick d n) (hT : T.cells.Nonempty) (hU : U.cells.Nonempty) :
    cellSetPairDist T.cells U.cells hT hU =
      (Finset.univ.filter fun i : Fin d ↦ Disjoint (T.sides i) (U.sides i)).card := by
  apply le_antisymm
  · have ⟨x₀, hx₀⟩ := hT; have ⟨y₀, hy₀⟩ := hU
    have hinter : ∀ i : Fin d, ¬ Disjoint (T.sides i) (U.sides i) →
        ∃ a, a ∈ T.sides i ∧ a ∈ U.sides i := fun _ h ↦ Finset.not_disjoint_iff.mp h
    let x : Fin d → Fin n :=
      fun i ↦ if hd : Disjoint (T.sides i) (U.sides i) then x₀ i else (hinter i hd).choose
    let y : Fin d → Fin n :=
      fun i ↦ if hd : Disjoint (T.sides i) (U.sides i) then y₀ i else (hinter i hd).choose
    have hx : x ∈ T.cells := mem_cells_iff.mpr fun i ↦ by
      by_cases hd : Disjoint (T.sides i) (U.sides i)
      · simp [x, hd, mem_cells_iff.mp hx₀ i]
      · simp [x, hd, (hinter i hd).choose_spec.1]
    have hy : y ∈ U.cells := mem_cells_iff.mpr fun i ↦ by
      by_cases hd : Disjoint (T.sides i) (U.sides i)
      · simp [y, hd, mem_cells_iff.mp hy₀ i]
      · simp [y, hd, (hinter i hd).choose_spec.2]
    have hfilt : (Finset.univ.filter fun i : Fin d ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin d ↦ Disjoint (T.sides i) (U.sides i) := Finset.ext fun i ↦ by
      by_cases hd : Disjoint (T.sides i) (U.sides i)
      · simp [x, y, hd, show x₀ i ≠ y₀ i from fun heq ↦
          Finset.disjoint_left.mp hd (mem_cells_iff.mp hx₀ i) (heq ▸ mem_cells_iff.mp hy₀ i)]
      · simp [x, y, hd]
    exact (cellSetPairDist_le_of_mem hT hU hx hy).trans_eq (by rw [hammingDist, hfilt])
  · rw [le_cellSetPairDist_iff]; intro x hx y hy; refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun hxy ↦ Finset.disjoint_left.mp hi (mem_cells_iff.mp hx i) (hxy ▸ mem_cells_iff.mp hy i)

end Basic

/-! ### Real bricks, complement-flip partitions, spheres, remote mates, and auxiliaries -/

section PartitionAndStructure
variable {d n : ℕ}

/-- A brick `T` is real when every edge satisfies `1 ≤ T.edge i ∧ T.edge i < n`. -/
def IsReal (T : Brick d n) : Prop := ∀ i : Fin d, 1 ≤ T.edge i ∧ T.edge i < n
lemma isReal_def (T : Brick d n) : T.IsReal = ∀ i : Fin d, 1 ≤ T.edge i ∧ T.edge i < n := rfl
@[grind =] lemma isReal_iff {T : Brick d n} :
    T.IsReal ↔ ∀ i : Fin d, 1 ≤ T.edge i ∧ T.edge i < n := Iff.rfl
/-- Every real brick is non-degenerate. -/
theorem IsReal.isNonDegenerate {T : Brick d n} (hT : T.IsReal) : T.IsNonDegenerate :=
  isNonDegenerate_iff_one_le_edge.mpr fun i ↦ (hT i).1
/-- Every real brick has a nonempty cell set. -/
theorem IsReal.cells_nonempty {T : Brick d n} (hT : T.IsReal) : T.cells.Nonempty :=
  cells_nonempty_iff.mpr hT.isNonDegenerate
/-- Brick `T_I` complementing `T.sides i` for `i ∈ I` and keeping `T.sides i` for `i ∉ I`. -/
def flip (T : Brick d n) (I : Finset (Fin d)) : Brick d n :=
  ⟨fun i ↦ if i ∈ I then (T.sides i)ᶜ else T.sides i⟩
lemma flip_def (T : Brick d n) (I : Finset (Fin d)) :
    T.flip I = ⟨fun i ↦ if i ∈ I then (T.sides i)ᶜ else T.sides i⟩ := rfl
@[simp, grind =] lemma mem_sides_flip_iff {T : Brick d n} {I : Finset (Fin d)} {i : Fin d}
    {x : Fin n} : x ∈ (T.flip I).sides i ↔ if i ∈ I then x ∉ T.sides i else x ∈ T.sides i := by
  by_cases hI : i ∈ I <;> simp [flip_def, hI]
@[simp] theorem flip_empty (T : Brick d n) : T.flip ∅ = T := by ext i x; simp
/-- Iterated coordinate flips compose via symmetric difference `symmDiff I J`. -/
theorem flip_flip (T : Brick d n) (I J : Finset (Fin d)) :
    (T.flip I).flip J = T.flip (symmDiff I J) := by
  ext i x; by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [Finset.mem_symmDiff, hI, hJ]
@[simp] theorem flip_flip_self (T : Brick d n) (I : Finset (Fin d)) : (T.flip I).flip I = T := by
  rw [flip_flip, symmDiff_self, Finset.bot_eq_empty, flip_empty]
@[simp] theorem edge_flip (T : Brick d n) (I : Finset (Fin d)) (i : Fin d) :
    (T.flip I).edge i = if i ∈ I then n - T.edge i else T.edge i := by
  by_cases hI : i ∈ I <;> simp [flip_def, edge_def, hI, Finset.card_compl]
/-- Every complement flip `(origin e).flip I` of an origin-aligned brick is visible. -/
theorem isVisible_flip_origin (e : Fin d → ℕ) (I : Finset (Fin d)) :
    ((origin (n := n) e).flip I).IsVisible :=
  isVisible_iff_sides_eq_Icc.mpr fun i h ↦ eq_Icc_of_ordConnected h fun a ha b hb x hax hxb ↦ by
    by_cases hI : i ∈ I
    · simp only [mem_sides_flip_iff, hI, ↓reduceIte, mem_sides_origin_iff, not_lt] at ha ⊢
      exact le_trans ha hax
    · simp only [mem_sides_flip_iff, hI, ↓reduceIte, mem_sides_origin_iff] at hb ⊢
      exact Nat.lt_of_le_of_lt hxb hb
@[simp] theorem isReal_flip_iff {T : Brick d n} {I : Finset (Fin d)} :
    (T.flip I).IsReal ↔ T.IsReal := by
  rw [isReal_iff, isReal_iff]; refine forall_congr' fun i ↦ ?_
  by_cases hI : i ∈ I <;> simp only [edge_flip, hI, ↓reduceIte]; omega
/-- Distinct subsets `I ≠ J` yield bricks `T.flip I` and `T.flip J` with disjoint cell sets. -/
theorem disjoint_cells_flip_of_ne (T : Brick d n) {I J : Finset (Fin d)} (h : I ≠ J) :
    Disjoint (T.flip I).cells (T.flip J).cells :=
  Finset.disjoint_left.mpr fun x hxI hxJ ↦ h (Finset.ext fun i ↦ by
    have h1 := mem_cells_iff.mp hxI i; have h2 := mem_cells_iff.mp hxJ i
    by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all)
/-- The cells of all flipped bricks `T.flip I` cover the entire chessboard `Fin d → Fin n`. -/
theorem biUnion_cells_flip_powerset_univ (T : Brick d n) :
    (Finset.univ : Finset (Fin d)).powerset.biUnion (fun I ↦ (T.flip I).cells) = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.subset_univ, true_and,
    Finset.mem_univ, iff_true]
  refine ⟨Finset.univ.filter fun i ↦ x i ∉ T.sides i, mem_cells_iff.mpr fun i ↦ ?_⟩
  by_cases hxi : x i ∈ T.sides i <;> simp [hxi]

/-- Set of axes `{i : Fin d | 1 ≤ T.edge i ∧ T.edge i < n}` along which `T` is proper. -/
def properAxes (T : Brick d n) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ 1 ≤ T.edge i ∧ T.edge i < n
lemma properAxes_def (T : Brick d n) :
    T.properAxes = Finset.univ.filter fun i ↦ 1 ≤ T.edge i ∧ T.edge i < n := rfl
@[simp, grind =] lemma mem_properAxes_iff {T : Brick d n} {i : Fin d} :
    i ∈ T.properAxes ↔ 1 ≤ T.edge i ∧ T.edge i < n := by simp [properAxes_def]
/-- For a real brick `T`, `T.properAxes = Finset.univ`. -/
theorem properAxes_eq_univ_of_isReal {T : Brick d n} (hT : T.IsReal) :
    T.properAxes = Finset.univ := by ext i; simp [hT i]
@[simp] theorem properAxes_flip (T : Brick d n) (I : Finset (Fin d)) :
    (T.flip I).properAxes = T.properAxes := by
  ext i; by_cases hI : i ∈ I <;> simp only [mem_properAxes_iff, edge_flip, hI, ↓reduceIte]; omega
/-- For a nonempty brick `T`, `(T.flip I).cells` is nonempty if and only if `I ⊆ T.properAxes`. -/
theorem cells_flip_nonempty_iff {T : Brick d n} (hT : T.cells.Nonempty) {I : Finset (Fin d)} :
    (T.flip I).cells.Nonempty ↔ I ⊆ T.properAxes := by
  have h1 := isNonDegenerate_iff_one_le_edge.mp (cells_nonempty_iff.mp hT)
  rw [cells_nonempty_iff, isNonDegenerate_iff_one_le_edge, Finset.subset_iff]
  refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
  · have hi' := h i; simp only [edge_flip, hi, ↓reduceIte] at hi'
    exact mem_properAxes_iff.mpr ⟨h1 i, by omega⟩
  · by_cases hi : i ∈ I
    · have hp := mem_properAxes_iff.mp (h hi); simp only [edge_flip, hi, ↓reduceIte]; omega
    · simp [edge_flip, hi, h1 i]
/-- Every cell `x ∈ (T.flip I).cells` has Hamming distance `I.card` from a nonempty brick `T`. -/
theorem cellSetDist_cells_of_mem_flip {T : Brick d n} (hT : T.cells.Nonempty) {I : Finset (Fin d)}
    {x : Fin d → Fin n} (hx : x ∈ (T.flip I).cells) : cellSetDist T.cells hT x = I.card := by
  rw [T.cellSetDist_cells hT, show (Finset.univ.filter fun i : Fin d ↦ x i ∉ T.sides i) = I from
    Finset.ext fun i ↦ by have hi := mem_cells_iff.mp hx i; by_cases hI : i ∈ I <;> simp_all]
/-- Hamming distance from a nonempty brick `T` to any cell `c` is at most `T.properAxes.card`. -/
theorem cellSetDist_cells_le_card_properAxes {T : Brick d n} (hT : T.cells.Nonempty)
    (c : Fin d → Fin n) : cellSetDist T.cells hT c ≤ T.properAxes.card := by
  have h1 := isNonDegenerate_iff_one_le_edge.mp (cells_nonempty_iff.mp hT)
  rw [T.cellSetDist_cells hT]; refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  refine mem_properAxes_iff.mpr ⟨h1 i, lt_of_le_of_ne (T.edge_le i) fun heq ↦ hi ?_⟩
  rw [Finset.eq_univ_of_card (T.sides i) (heq.trans (Fintype.card_fin n).symm)]
  exact Finset.mem_univ _
/-- There exists a cell `c` achieving maximum Hamming distance `T.properAxes.card` from `T`. -/
theorem exists_cellSetDist_cells_eq_card_properAxes {T : Brick d n} (hT : T.cells.Nonempty) :
    ∃ c : Fin d → Fin n, cellSetDist T.cells hT c = T.properAxes.card := by
  obtain ⟨c, hc⟩ := (T.cells_flip_nonempty_iff hT).mpr Finset.Subset.rfl
  exact ⟨c, T.cellSetDist_cells_of_mem_flip hT hc⟩
/-- For any nonempty `T.flip I`, the Hamming distance between `T` and `T.flip I` equals `I.card`. -/
theorem cellSetPairDist_cells_flip {T : Brick d n} (hT : T.cells.Nonempty) {I : Finset (Fin d)}
    (hTI : (T.flip I).cells.Nonempty) :
    cellSetPairDist T.cells (T.flip I).cells hT hTI = I.card := by
  rw [cellSetPairDist_cells]; have hne := cells_nonempty_iff.mp hT
  have hfilt : (Finset.univ.filter fun i : Fin d ↦ Disjoint (T.sides i) ((T.flip I).sides i)) =
      I := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hI : i ∈ I
    · simp [flip_def, hI, disjoint_compl_right]
    · simp [flip_def, hI, (hne i).ne_empty]
  rw [hfilt]
/-- Minimum Hamming distance from a nonempty brick `T` to any nonempty brick `U` is at most
`T.properAxes.card`. -/
theorem cellSetPairDist_cells_le_card_properAxes {T U : Brick d n} (hT : T.cells.Nonempty)
    (hU : U.cells.Nonempty) : cellSetPairDist T.cells U.cells hT hU ≤ T.properAxes.card :=
  (cellSetPairDist_le_cellSetDist_of_mem hT hU hU.choose_spec).trans
    (T.cellSetDist_cells_le_card_properAxes hT hU.choose)
/-- There exists a nonempty brick `U` achieving maximum Hamming distance `T.properAxes.card`
from `T`. -/
theorem exists_cellSetPairDist_cells_eq_card_properAxes {T : Brick d n} (hT : T.cells.Nonempty) :
    ∃ (U : Brick d n) (hU : U.cells.Nonempty),
      cellSetPairDist T.cells U.cells hT hU = T.properAxes.card := by
  have hU : (T.flip T.properAxes).cells.Nonempty :=
    (T.cells_flip_nonempty_iff hT).mpr Finset.Subset.rfl
  exact ⟨T.flip T.properAxes, hU, T.cellSetPairDist_cells_flip hT hU⟩

/-- On `T.properAxes.powerset`, the map `I ↦ (T.flip I).cells` is injective. -/
theorem injOn_cells_flip_powerset {T : Brick d n} (hT : T.cells.Nonempty) :
    Set.InjOn (fun I ↦ (T.flip I).cells) (T.properAxes.powerset : Set (Finset (Fin d))) := by
  intro I hI J _ hIJ; dsimp only at hIJ; by_contra hne
  obtain ⟨x, hx⟩ := (T.cells_flip_nonempty_iff hT).mpr (Finset.mem_powerset.mp hI)
  exact Finset.disjoint_left.mp (T.disjoint_cells_flip_of_ne hne) hx (hIJ ▸ hx)
/-- `brickSphere T.cells hT r` is the disjoint union of `(T.flip I).cells` over `|I| = r`. -/
theorem brickSphere_cells_eq_biUnion_flip {T : Brick d n} (hT : T.cells.Nonempty) (r : ℕ) :
    brickSphere T.cells hT r = (T.properAxes.powersetCard r).biUnion fun I ↦ (T.flip I).cells := by
  ext c; simp only [mem_brickSphere_iff, Finset.mem_biUnion, Finset.mem_powersetCard]
  refine ⟨fun hr ↦ ?_,
    fun ⟨I, ⟨_, hcard⟩, hc⟩ ↦ (T.cellSetDist_cells_of_mem_flip hT hc).trans hcard⟩
  let I : Finset (Fin d) := Finset.univ.filter fun i ↦ c i ∉ T.sides i
  have hcI : c ∈ (T.flip I).cells := mem_cells_iff.mpr fun i ↦ by
    by_cases hci : c i ∈ T.sides i <;> simp [I, hci]
  exact ⟨I, ⟨(T.cells_flip_nonempty_iff hT).mp ⟨c, hcI⟩,
    (T.cellSetDist_cells hT c).symm.trans hr⟩, hcI⟩
/-- For real `T`, `brickSphere T.cells _ r` is the union of `(T.flip I).cells` (`|I| = r`). -/
theorem IsReal.brickSphere_cells_eq_biUnion_flip {T : Brick d n} (hT : T.IsReal) (r : ℕ) :
    brickSphere T.cells hT.cells_nonempty r =
      (Finset.univ.powersetCard r).biUnion fun I ↦ (T.flip I).cells := by
  rw [T.brickSphere_cells_eq_biUnion_flip hT.cells_nonempty r, properAxes_eq_univ_of_isReal hT]
/-- Number of distinct disjoint bricks `(T.flip I).cells` at distance `r` from `T`. -/
theorem card_image_cells_flip_powersetCard {T : Brick d n} (hT : T.cells.Nonempty) (r : ℕ) :
    ((T.properAxes.powersetCard r).image fun I ↦ (T.flip I).cells).card =
      T.properAxes.card.choose r := by
  rw [Finset.card_image_of_injOn ((T.injOn_cells_flip_powerset hT).mono fun I hI ↦
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hI).1), Finset.card_powersetCard]
/-- For real `T`, there are `d.choose r` distinct disjoint bricks at distance `r` from `T`. -/
theorem IsReal.card_image_cells_flip_powersetCard {T : Brick d n} (hT : T.IsReal) (r : ℕ) :
    (((Finset.univ : Finset (Fin d)).powersetCard r).image fun I ↦ (T.flip I).cells).card =
      d.choose r := by
  simpa [properAxes_eq_univ_of_isReal hT] using
    T.card_image_cells_flip_powersetCard hT.cells_nonempty r
/-- The volume of `brickSphere T.cells hT r` equals `∑ I ∈ T.properAxes.powersetCard r, V(T_I)`. -/
theorem card_brickSphere_cells {T : Brick d n} (hT : T.cells.Nonempty) (r : ℕ) :
    (brickSphere T.cells hT r).card = ∑ I ∈ T.properAxes.powersetCard r, (T.flip I).volume := by
  rw [T.brickSphere_cells_eq_biUnion_flip hT r,
    Finset.card_biUnion fun I _ J _ h ↦ T.disjoint_cells_flip_of_ne h]; rfl

/-- Finite partition of `Fin d → Fin n` into `2 ^ T.properAxes.card` disjoint bricks `T_I`. -/
def finpartition (T : Brick d n) (hT : T.cells.Nonempty) :
    Finpartition (Finset.univ : Finset (Fin d → Fin n)) where
  parts := T.properAxes.powerset.image fun I ↦ (T.flip I).cells
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun A hA B hB hAB ↦ by
    obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨J, -, rfl⟩ := Finset.mem_image.mp hB
    exact T.disjoint_cells_flip_of_ne fun h ↦ hAB (h ▸ rfl)
  sup_parts := by
    rw [Finset.sup_image, Function.id_comp, Finset.sup_eq_biUnion]; ext x
    simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_univ, iff_true]
    obtain ⟨I, -, hxI⟩ := Finset.mem_biUnion.mp
      (T.biUnion_cells_flip_powerset_univ.symm ▸ Finset.mem_univ x)
    exact ⟨I, (T.cells_flip_nonempty_iff hT).mp ⟨x, hxI⟩, hxI⟩
  bot_notMem := by
    rw [Finset.mem_image]; rintro ⟨I, hI, hbot⟩; rw [Finset.bot_eq_empty] at hbot
    exact ((T.cells_flip_nonempty_iff hT).mpr (Finset.mem_powerset.mp hI)).ne_empty hbot
lemma finpartition_def (T : Brick d n) (hT : T.cells.Nonempty) :
    T.finpartition hT = ⟨T.properAxes.powerset.image fun I ↦ (T.flip I).cells,
      (T.finpartition hT).supIndep, (T.finpartition hT).sup_parts,
      (T.finpartition hT).bot_notMem⟩ := rfl
/-- The parts of `T.finpartition hT` are the cell sets `(T.flip I).cells` for `I ⊆ T.properAxes`. -/
lemma parts_finpartition (T : Brick d n) (hT : T.cells.Nonempty) :
    (T.finpartition hT).parts = T.properAxes.powerset.image fun I ↦ (T.flip I).cells := rfl
@[simp] theorem card_parts_finpartition (T : Brick d n) (hT : T.cells.Nonempty) :
    (T.finpartition hT).parts.card = 2 ^ T.properAxes.card := by
  rw [parts_finpartition, Finset.card_image_of_injOn (T.injOn_cells_flip_powerset hT),
    Finset.card_powerset]
/-- Any nonempty brick `T.flip I` in the partition generated by `T` generates the same partition. -/
theorem finpartition_flip {T : Brick d n} (hT : T.cells.Nonempty) {I : Finset (Fin d)}
    (hTI : (T.flip I).cells.Nonempty) : (T.flip I).finpartition hTI = T.finpartition hT := by
  have hI : I ⊆ T.properAxes := (T.cells_flip_nonempty_iff hT).mp hTI
  rw [Finpartition.ext_iff]; ext U
  simp only [parts_finpartition, properAxes_flip, Finset.mem_image, Finset.mem_powerset, flip_flip]
  exact ⟨fun ⟨J, hJ, hUJ⟩ ↦ ⟨symmDiff I J, symmDiff_le_sup.trans (Finset.union_subset hI hJ), hUJ⟩,
    fun ⟨K, hK, hUK⟩ ↦ ⟨symmDiff I K, symmDiff_le_sup.trans (Finset.union_subset hI hK),
      by rwa [symmDiff_symmDiff_cancel_left]⟩⟩
/-- Every part `U` of `T.finpartition hT.cells_nonempty` at Hamming distance `k` from a real
brick `T` equals `(T.flip I).cells` for some `I : Finset (Fin d)` of cardinality `k` whose
edges are `n - T.edge i` for `i ∈ I` and `T.edge i` for `i ∉ I`. -/
theorem IsReal.mem_parts_finpartition_spec {T : Brick d n} (hT : T.IsReal)
    {U : Finset (Fin d → Fin n)} (hUmem : U ∈ (T.finpartition hT.cells_nonempty).parts)
    (hU : U.Nonempty) {k : ℕ} (hk : cellSetPairDist T.cells U hT.cells_nonempty hU = k) :
    ∃ I : Finset (Fin d), I.card = k ∧ U = (T.flip I).cells ∧
      (∀ i ∈ I, (T.flip I).edge i = n - T.edge i) ∧
      (∀ i ∉ I, (T.flip I).edge i = T.edge i) := by
  obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp (T.parts_finpartition hT.cells_nonempty ▸ hUmem)
  refine ⟨I, ?_, rfl, fun i hi ↦ by simp [edge_flip, hi], fun i hi ↦ by simp [edge_flip, hi]⟩
  rw [← hk, T.cellSetPairDist_cells_flip hT.cells_nonempty hU]
/-- For `e : Fin d → ℕ` with `∀ i, 1 ≤ e i ∧ e i < n`, the flipped origin brick
`(origin (n := n) e).flip I` contains the chessboard vertex
`fun i ↦ if i ∈ I then ⟨n - 1, _⟩ else ⟨0, _⟩`. -/
theorem origin_flip_vertex_mem [NeZero n] {e : Fin d → ℕ}
    (he : ∀ i : Fin d, 1 ≤ e i ∧ e i < n) (I : Finset (Fin d)) :
    (fun i : Fin d ↦ if i ∈ I then ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ else
      (⟨0, NeZero.pos n⟩ : Fin n)) ∈ ((origin (n := n) e).flip I).cells := by
  refine mem_cells_iff.mpr fun i ↦ ?_
  have ⟨h1, hlt⟩ := he i
  by_cases hI : i ∈ I
  · simp only [hI, ↓reduceIte, mem_sides_flip_iff, mem_sides_origin_iff, not_lt]
    omega
  · simp only [hI, ↓reduceIte, mem_sides_flip_iff, mem_sides_origin_iff]
    omega
/-- For `e : Fin d → ℕ` with `∀ i, 1 ≤ e i ∧ e i < n`, the map sending `I : Finset (Fin d)` to
the chessboard vertex `fun i ↦ if i ∈ I then ⟨n - 1, _⟩ else ⟨0, _⟩` is injective on
`Finset (Fin d)`. -/
theorem injOn_origin_flip_vertex [NeZero n] {e : Fin d → ℕ}
    (he : ∀ i : Fin d, 1 ≤ e i ∧ e i < n) :
    Set.InjOn (fun I : Finset (Fin d) ↦ fun i : Fin d ↦
      if i ∈ I then ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ else
        (⟨0, NeZero.pos n⟩ : Fin n)) Set.univ := by
  intro I _ J _ hIJ
  ext i
  have ⟨h1, hlt⟩ := he i
  have hval := congrFun hIJ i
  dsimp only at hval
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp [hI, hJ] at hval ⊢ <;> omega

/-- Remote mate `T.flip Finset.univ` obtained by taking the complement of every side of `T`. -/
def remoteMate (T : Brick d n) : Brick d n := T.flip Finset.univ
lemma remoteMate_def (T : Brick d n) : T.remoteMate = T.flip Finset.univ := rfl
@[simp] theorem remoteMate_remoteMate (T : Brick d n) : T.remoteMate.remoteMate = T := by
  rw [remoteMate_def, remoteMate_def, flip_flip_self]
@[simp] lemma sides_remoteMate (T : Brick d n) (i : Fin d) :
    T.remoteMate.sides i = (T.sides i)ᶜ := by simp [remoteMate_def, flip_def]
@[simp] theorem edge_remoteMate (T : Brick d n) (i : Fin d) :
    T.remoteMate.edge i = n - T.edge i := by simp [remoteMate_def]
@[simp] theorem isReal_remoteMate_iff {T : Brick d n} : T.remoteMate.IsReal ↔ T.IsReal := by
  simp [remoteMate_def]
/-- Bricks `T` and `U` in `Fin d → Fin n` are remote when both are nonempty and at distance `d`. -/
def IsRemote (T U : Brick d n) : Prop :=
  ∃ (hT : T.cells.Nonempty) (hU : U.cells.Nonempty), cellSetPairDist T.cells U.cells hT hU = d
lemma isRemote_def (T U : Brick d n) : T.IsRemote U =
    ∃ (hT : T.cells.Nonempty) (hU : U.cells.Nonempty),
      cellSetPairDist T.cells U.cells hT hU = d := rfl
@[grind =] lemma isRemote_iff {T U : Brick d n} : T.IsRemote U ↔
    ∃ (hT : T.cells.Nonempty) (hU : U.cells.Nonempty),
      cellSetPairDist T.cells U.cells hT hU = d := Iff.rfl
/-- Bricks `T` and `U` form a remote couple when both are nonempty and `U.cells = S_d(T)`. -/
def IsRemoteCouple (T U : Brick d n) : Prop :=
  ∃ (hT : T.cells.Nonempty), U.cells.Nonempty ∧ U.cells = brickSphere T.cells hT d
lemma isRemoteCouple_def (T U : Brick d n) : T.IsRemoteCouple U =
    ∃ (hT : T.cells.Nonempty), U.cells.Nonempty ∧ U.cells = brickSphere T.cells hT d := rfl
@[grind =] lemma isRemoteCouple_iff {T U : Brick d n} : T.IsRemoteCouple U ↔
    ∃ (hT : T.cells.Nonempty), U.cells.Nonempty ∧ U.cells = brickSphere T.cells hT d := Iff.rfl
/-- Remoteness of bricks is symmetric. -/
theorem IsRemote.symm {T U : Brick d n} (h : T.IsRemote U) : U.IsRemote T := by
  obtain ⟨hT, hU, hd⟩ := h; exact ⟨hU, hT, (cellSetPairDist_comm U.cells T.cells hU hT).trans hd⟩
/-- For `1 ≤ d`, remote bricks have disjoint cell sets. -/
theorem IsRemote.disjoint_cells (hd : 1 ≤ d) {T U : Brick d n} (h : T.IsRemote U) :
    Disjoint T.cells U.cells := by
  obtain ⟨hT, hU, hdist⟩ := h; exact disjoint_of_cellSetPairDist_pos (by omega)
/-- Every remote couple `(T, U)` consists of remote bricks. -/
theorem IsRemoteCouple.isRemote {T U : Brick d n} (h : T.IsRemoteCouple U) : T.IsRemote U := by
  obtain ⟨hT, hU, hsph⟩ := h
  refine ⟨hT, hU, le_antisymm (cellSetPairDist_le_dim T.cells U.cells hT hU) ?_⟩
  rw [le_cellSetPairDist_iff]; intro x hx y hy
  exact (mem_brickSphere_iff.mp (hsph ▸ hy)).symm.le.trans (cellSetDist_le_of_mem hT hx y)
/-- For `1 ≤ d`, any brick `T` and its remote mate `T.remoteMate` have disjoint cell sets. -/
theorem disjoint_cells_remoteMate (hd : 1 ≤ d) (T : Brick d n) :
    Disjoint T.cells T.remoteMate.cells :=
  Finset.disjoint_left.mpr fun x hxT hxR ↦ by
    have h1 := mem_cells_iff.mp hxT ⟨0, hd⟩; have h2 := mem_cells_iff.mp hxR ⟨0, hd⟩
    simp [h1] at h2
/-- Every real brick `T` forms a remote couple with its remote mate `T.remoteMate`. -/
theorem IsReal.isRemoteCouple_remoteMate {T : Brick d n} (hT : T.IsReal) :
    T.IsRemoteCouple T.remoteMate := by
  have hpow : (Finset.univ : Finset (Fin d)).powersetCard d = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
  refine ⟨hT.cells_nonempty, (isReal_remoteMate_iff.mpr hT).cells_nonempty, ?_⟩
  rw [hT.brickSphere_cells_eq_biUnion_flip d, hpow, Finset.singleton_biUnion, remoteMate_def]
private lemma eq_of_cells_eq {U V : Brick d n} (hU : U.cells.Nonempty)
    (h : U.cells = V.cells) : U = V := by
  obtain ⟨x₀, hx₀⟩ := hU
  have hx₀V : x₀ ∈ V.cells := h ▸ hx₀
  ext i a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · have hmem : Function.update x₀ i a ∈ U.cells := mem_cells_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simpa [hji] using mem_cells_iff.mp hx₀ j
    have hmemV : Function.update x₀ i a ∈ V.cells := h ▸ hmem
    simpa using mem_cells_iff.mp hmemV i
  · have hmem : Function.update x₀ i a ∈ V.cells := mem_cells_iff.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using ha
      · simpa [hji] using mem_cells_iff.mp hx₀V j
    have hmemU : Function.update x₀ i a ∈ U.cells := h.symm ▸ hmem
    simpa using mem_cells_iff.mp hmemU i
private lemma IsRemoteCouple.properAxes_eq_univ {T U : Brick d n} (h : T.IsRemoteCouple U) :
    T.properAxes = Finset.univ := by
  obtain ⟨hT, hU, hsph⟩ := h
  refine Finset.eq_univ_of_card T.properAxes (le_antisymm
    (by simpa using Finset.card_le_univ T.properAxes) ?_)
  by_contra! hlt
  have hpow : T.properAxes.powersetCard d = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa using hlt)
  rw [brickSphere_cells_eq_biUnion_flip hT d, hpow, Finset.biUnion_empty] at hsph
  exact hU.ne_empty hsph
/-- If `(T, U)` is a remote couple, then `U` equals the remote mate `T.remoteMate`. -/
theorem IsRemoteCouple.eq_remoteMate {T U : Brick d n} (h : T.IsRemoteCouple U) :
    U = T.remoteMate := by
  have huniv := h.properAxes_eq_univ
  obtain ⟨hT, hU, hsph⟩ := h
  have hpow : T.properAxes.powersetCard d = {Finset.univ} := by
    simpa [huniv] using Finset.powersetCard_self (Finset.univ : Finset (Fin d))
  rw [brickSphere_cells_eq_biUnion_flip hT d, hpow, Finset.singleton_biUnion,
    ← remoteMate_def] at hsph
  exact eq_of_cells_eq hU hsph
/-- Being a remote couple is symmetric: if `(T, U)` is a remote couple, then so is `(U, T)`. -/
theorem IsRemoteCouple.symm {T U : Brick d n} (h : T.IsRemoteCouple U) :
    U.IsRemoteCouple T := by
  have hTreal : T.IsReal := fun i ↦
    mem_properAxes_iff.mp (h.properAxes_eq_univ ▸ Finset.mem_univ i)
  have hUeq : U = T.remoteMate := h.eq_remoteMate
  have hUreal : U.IsReal := hUeq ▸ isReal_remoteMate_iff.mpr hTreal
  simpa [hUeq] using hUreal.isRemoteCouple_remoteMate

/-- Auxiliary brick `T.flip {i}` of `T` along axis `i`. -/
def auxiliary (T : Brick d n) (i : Fin d) : Brick d n := T.flip {i}
lemma auxiliary_def (T : Brick d n) (i : Fin d) : T.auxiliary i = T.flip {i} := rfl
@[simp] theorem auxiliary_auxiliary (T : Brick d n) (i : Fin d) :
    (T.auxiliary i).auxiliary i = T := by simp [auxiliary_def]
@[simp] theorem edge_auxiliary_self (T : Brick d n) (i : Fin d) :
    (T.auxiliary i).edge i = n - T.edge i := by simp [auxiliary_def]
@[simp] theorem edge_auxiliary_of_ne (T : Brick d n) {i j : Fin d} (h : j ≠ i) :
    (T.auxiliary i).edge j = T.edge j := by simp [auxiliary_def, h]
@[simp] theorem orthArea_auxiliary_self (T : Brick d n) (i : Fin d) :
    (T.auxiliary i).orthArea i = T.orthArea i :=
  Finset.prod_congr rfl fun _ hj ↦ T.edge_auxiliary_of_ne (Finset.ne_of_mem_erase hj)
@[simp] theorem isReal_auxiliary_iff {T : Brick d n} {i : Fin d} :
    (T.auxiliary i).IsReal ↔ T.IsReal := by simp [auxiliary_def]
/-- Brick obtained from `T` by replacing `T.sides i` with `Finset.univ` along axis `i`. -/
def spanAxis (T : Brick d n) (i : Fin d) : Brick d n :=
  ⟨fun k ↦ if k = i then Finset.univ else T.sides k⟩
lemma spanAxis_def (T : Brick d n) (i : Fin d) :
    T.spanAxis i = ⟨fun k ↦ if k = i then Finset.univ else T.sides k⟩ := rfl
@[simp, grind =] lemma mem_sides_spanAxis_iff {T : Brick d n} {i k : Fin d} {x : Fin n} :
    x ∈ (T.spanAxis i).sides k ↔ (k ≠ i → x ∈ T.sides k) := by
  by_cases hki : k = i <;> simp [spanAxis_def, hki]
/-- Any brick `T` and its auxiliary brick `T.auxiliary i` have disjoint cell sets. -/
theorem disjoint_cells_auxiliary (T : Brick d n) (i : Fin d) :
    Disjoint T.cells (T.auxiliary i).cells := by
  simpa [auxiliary_def] using T.disjoint_cells_flip_of_ne (Finset.singleton_ne_empty i).symm
/-- The union of `T.cells` and `(T.auxiliary i).cells` equals `(T.spanAxis i).cells`. -/
theorem cells_union_auxiliary (T : Brick d n) (i : Fin d) :
    T.cells ∪ (T.auxiliary i).cells = (T.spanAxis i).cells := by
  ext x; simp only [Finset.mem_union, mem_cells_iff, auxiliary_def, mem_sides_flip_iff,
    Finset.mem_singleton, mem_sides_spanAxis_iff]
  refine ⟨fun h k hki ↦ h.elim (fun h ↦ h k) (fun h ↦ by simpa [hki] using h k), fun h ↦ ?_⟩
  by_cases hxi : x i ∈ T.sides i
  · exact Or.inl fun k ↦ if hki : k = i then hki ▸ hxi else h k hki
  · exact Or.inr fun k ↦ by by_cases hki : k = i <;> simp [hki, hxi, h k]
/-- The sum of the volumes of `T` and `T.auxiliary i` equals the volume of `T.spanAxis i`. -/
theorem volume_add_volume_auxiliary (T : Brick d n) (i : Fin d) :
    T.volume + (T.auxiliary i).volume = (T.spanAxis i).volume := by
  rw [volume_def, volume_def, volume_def,
    ← Finset.card_union_of_disjoint (T.disjoint_cells_auxiliary i), T.cells_union_auxiliary i]
@[simp] theorem edge_spanAxis_self (T : Brick d n) (i : Fin d) : (T.spanAxis i).edge i = n := by
  simp [spanAxis_def, edge_def]
@[simp] theorem edge_spanAxis_of_ne (T : Brick d n) {i j : Fin d} (h : j ≠ i) :
    (T.spanAxis i).edge j = T.edge j := by simp [spanAxis_def, edge_def, h]
@[simp] theorem orthArea_spanAxis_self (T : Brick d n) (i : Fin d) :
    (T.spanAxis i).orthArea i = T.orthArea i :=
  Finset.prod_congr rfl fun _ hj ↦ T.edge_spanAxis_of_ne (Finset.ne_of_mem_erase hj)
/-- The volume of `T.spanAxis i` equals `T.orthArea i * n`. -/
theorem volume_spanAxis (T : Brick d n) (i : Fin d) : (T.spanAxis i).volume = T.orthArea i * n := by
  rw [← (T.spanAxis i).orthArea_mul_edge i, orthArea_spanAxis_self, edge_spanAxis_self]
/-- For a real brick `T`, each auxiliary brick `T.auxiliary i` has Hamming distance `1` from `T`. -/
theorem IsReal.cellSetPairDist_auxiliary {T : Brick d n} (hT : T.IsReal) (i : Fin d) :
    cellSetPairDist T.cells (T.auxiliary i).cells hT.cells_nonempty
      ((isReal_auxiliary_iff.mpr hT).cells_nonempty) = 1 := by
  simpa [auxiliary_def] using
    T.cellSetPairDist_cells_flip hT.cells_nonempty ((isReal_auxiliary_iff.mpr hT).cells_nonempty)
/-- For a real brick `T`, `T.auxiliary` is injective (`T` has `d` distinct auxiliary bricks). -/
theorem IsReal.auxiliary_injective {T : Brick d n} (hT : T.IsReal) :
    Function.Injective T.auxiliary := fun i j hij ↦ by
  by_contra hne; obtain ⟨x, hx⟩ := hT.isNonDegenerate i
  have h1 : x ∉ (T.auxiliary i).sides i := by simp [auxiliary_def, hx]
  exact h1 (hij ▸ by simp [auxiliary_def, hne, hx])

/-- A brick `T` is an `n`-brick when at least one edge of `T` has length `n`. -/
def IsNBrick (T : Brick d n) : Prop := ∃ i : Fin d, T.edge i = n
lemma isNBrick_def (T : Brick d n) : T.IsNBrick = ∃ i : Fin d, T.edge i = n := rfl
@[grind =] lemma isNBrick_iff {T : Brick d n} : T.IsNBrick ↔ ∃ i : Fin d, T.edge i = n := Iff.rfl
/-- A brick `T` is an `n^2`-brick when at least two edges of `T` have length `n`. -/
def IsNSqBrick (T : Brick d n) : Prop :=
  2 ≤ (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card
lemma isNSqBrick_def (T : Brick d n) :
    T.IsNSqBrick = (2 ≤ (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card) := rfl
@[grind =] lemma isNSqBrick_iff {T : Brick d n} :
    T.IsNSqBrick ↔ 2 ≤ (Finset.univ.filter fun i : Fin d ↦ T.edge i = n).card := Iff.rfl
/-- Every `n^2`-brick is an `n`-brick. -/
theorem IsNSqBrick.isNBrick {T : Brick d n} (h : T.IsNSqBrick) : T.IsNBrick := by
  obtain ⟨i, hi⟩ := (Finset.card_pos (s := Finset.univ.filter fun i : Fin d ↦ T.edge i = n)).mp
    (by rw [isNSqBrick_iff] at h; omega)
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩
/-- For every axis `i : Fin d`, `T.spanAxis i` is an `n`-brick. -/
theorem isNBrick_spanAxis (T : Brick d n) (i : Fin d) : (T.spanAxis i).IsNBrick :=
  ⟨i, T.edge_spanAxis_self i⟩
/-- A non-degenerate brick is an `n`-brick if and only if it is not a real brick. -/
theorem isNBrick_iff_not_isReal {T : Brick d n} (hT : T.IsNonDegenerate) :
    T.IsNBrick ↔ ¬ T.IsReal := by
  refine ⟨fun ⟨i, hi⟩ hR ↦ (hi ▸ (hR i).2).false, fun hnot ↦ ?_⟩
  rw [isReal_iff] at hnot; push Not at hnot; obtain ⟨i, hi⟩ := hnot
  exact ⟨i, le_antisymm (T.edge_le i) (hi (isNonDegenerate_iff_one_le_edge.mp hT i))⟩
/-- Brick representing the `(d - 1)`-dimensional coordinate subspace `chessSubspace d n i j`. -/
def ofSubspace (d n : ℕ) (i : Fin d) (j : Fin n) : Brick d n :=
  ⟨fun k ↦ if k = i then {j} else Finset.univ⟩
lemma ofSubspace_def (d n : ℕ) (i : Fin d) (j : Fin n) :
    ofSubspace d n i j = ⟨fun k ↦ if k = i then {j} else Finset.univ⟩ := rfl
@[simp, grind =] lemma mem_sides_ofSubspace_iff {i k : Fin d} {j x : Fin n} :
    x ∈ (ofSubspace d n i j).sides k ↔ (k = i → x = j) := by
  by_cases hki : k = i <;> simp [ofSubspace_def, hki]
/-- The cell set of `ofSubspace d n i j` equals `chessSubspace d n i j`. -/
theorem cells_ofSubspace (d n : ℕ) (i : Fin d) (j : Fin n) :
    (ofSubspace d n i j).cells = chessSubspace d n i j := by ext x; simp
/-- Every `(d - 1)`-dimensional subspace `ofSubspace d n i j` with `2 ≤ d` is an `n`-brick. -/
theorem isNBrick_ofSubspace (hd : 2 ≤ d) (i : Fin d) (j : Fin n) :
    (ofSubspace d n i j).IsNBrick := by
  obtain ⟨k, hk⟩ := (Finset.card_pos (s := Finset.univ.erase i)).mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨k, by simp [ofSubspace_def, edge_def, Finset.ne_of_mem_erase hk]⟩

end PartitionAndStructure
end Brick

/-! ### Distribution Theorem, density, deflection, Main Theorem, and prime-order corollary -/

namespace LatinSuperCube

section Distribution
variable {d n : ℕ}

/-- Every product subsystem `T` can be moved to the origin cuboid `Brick.origin T.edge` by an
isotopy of `L`. -/
theorem exists_isotopic_card_rooks_inter_origin (L : LatinSuperCube d n) (T : Brick d n) :
    ∃ L' : LatinSuperCube d n, L.Isotopic L' ∧
      (L'.rooks ∩ (Brick.origin T.edge).cells).card = (L.rooks ∩ T.cells).card := by
  obtain ⟨σ, hσ⟩ := T.exists_permute_eq_origin
  exact ⟨L.permuteLayers σ, L.isotopic_permuteLayers σ,
    hσ ▸ Brick.card_rooks_inter_permuteLayers_permute L σ T⟩

/-- If `T.edge i = n`, the rook count of `L : LatinSuperCube d n` in `T` equals `T.orthArea i`. -/
theorem card_rooks_inter_of_edge_eq (L : LatinSuperCube d n) {T : Brick d n} {i : Fin d}
    (hi : T.edge i = n) : (L.rooks ∩ T.cells).card = T.orthArea i := by
  have hsides : T.sides i = Finset.univ :=
    Finset.eq_univ_of_card (T.sides i) (hi.trans (Fintype.card_fin n).symm)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : IsEmpty (Fin d → Fin 0) := ⟨fun f ↦ (f i).elim0⟩
    rw [Finset.eq_empty_of_isEmpty (L.rooks ∩ T.cells), Finset.card_empty]
    by_cases hd1 : d = 1
    · subst hd1; have hcard := L.card_rooks
      rw [Finset.eq_empty_of_isEmpty L.rooks] at hcard; simp at hcard
    · obtain ⟨j, hj⟩ := (Finset.card_pos (s := Finset.univ.erase i)).mp (by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        have := i.isLt; omega)
      exact (Finset.prod_eq_zero hj (Nat.eq_zero_of_le_zero (T.edge_le j))).symm
  · let S' : Finset (Fin d) := Finset.univ.erase i
    let P : Finset (S' → Fin n) := Fintype.piFinset fun k : S' ↦ T.sides k.1
    let lift : (S' → Fin n) → (Fin d → Fin n) :=
      fun u j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else ⟨0, hn⟩
    have hpart : (L.rooks ∩ T.cells).card =
        ∑ u ∈ P, ((L.rooks ∩ T.cells).filter fun x ↦ (fun k : S' ↦ x k.1) = u).card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]; refine congrArg Finset.card (Finset.ext ?_)
      intro x; simp only [Finset.mem_filter, Finset.mem_inter, Brick.mem_cells_iff, P,
        Fintype.mem_piFinset, Subtype.forall]; exact ⟨fun h ↦ ⟨h, fun k _ ↦ h.2 k⟩, fun h ↦ h.1⟩
    have hfiber : ∀ u ∈ P, ((L.rooks ∩ T.cells).filter fun x ↦ (fun k : S' ↦ x k.1) = u) =
        L.rooks ∩ chessFile i (lift u) := fun u hu ↦ Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_inter, Brick.mem_cells_iff, mem_chessFile_iff, lift]
      refine ⟨fun ⟨⟨hxR, _⟩, hxu⟩ ↦ ⟨hxR, fun j hji ↦ ?_⟩,
        fun ⟨hxR, hxf⟩ ↦ ⟨⟨hxR, fun j ↦ ?_⟩, funext fun ⟨j, hjS⟩ ↦ ?_⟩⟩
      · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        simp [hjS, congrFun hxu ⟨j, hjS⟩]
      · by_cases hji : j = i
        · simp [hji, hsides]
        · have hjS : j ∈ S' := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
          rw [show x j = u ⟨j, hjS⟩ by simpa [hjS] using hxf j hji]
          exact Fintype.mem_piFinset.mp hu ⟨j, hjS⟩
      · simpa [hjS] using hxf j (Finset.mem_erase.mp hjS).1
    have hPcard : P.card = T.orthArea i := by
      simp only [P, Fintype.card_piFinset, Brick.orthArea_def, Brick.edge_def]
      exact Finset.prod_coe_sort S' fun j ↦ (T.sides j).card
    rw [hpart, Finset.sum_congr rfl fun u hu ↦ by
      rw [hfiber u hu, L.card_rooks_inter_chessFile i (lift u)]]; simp [hPcard]

/-- Over `ℚ` (`n ≠ 0`), if `T.edge i = n`, the rook count of `L` in `T` equals `T.volume / n`. -/
theorem ratCast_card_rooks_inter_of_edge_eq [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    {i : Fin d} (hi : T.edge i = n) :
    ((L.rooks ∩ T.cells).card : ℚ) = (T.volume : ℚ) / (n : ℚ) := by
  have hvol : T.orthArea i * n = T.volume := by rw [← T.orthArea_mul_edge i, hi]
  rw [L.card_rooks_inter_of_edge_eq hi, eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    ← Nat.cast_mul, hvol]
/-- Over `ℚ` (`n ≠ 0`), any `n`-brick `T` contains `T.volume / n` rooks of `L`. -/
theorem ratCast_card_rooks_inter_of_isNBrick [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.IsNBrick) : ((L.rooks ∩ T.cells).card : ℚ) = (T.volume : ℚ) / (n : ℚ) := by
  obtain ⟨i, hi⟩ := hT; exact L.ratCast_card_rooks_inter_of_edge_eq hi
/-- The total number of rooks of `L` in `T` and `T.auxiliary i` equals `T.orthArea i`. -/
theorem card_rooks_inter_add_auxiliary (L : LatinSuperCube d n) (T : Brick d n) (i : Fin d) :
    (L.rooks ∩ T.cells).card + (L.rooks ∩ (T.auxiliary i).cells).card = T.orthArea i := by
  rw [← Finset.card_union_of_disjoint
    ((T.disjoint_cells_auxiliary i).mono inf_le_right inf_le_right),
    ← Finset.inter_union_distrib_left, T.cells_union_auxiliary i,
    L.card_rooks_inter_of_edge_eq (T.edge_spanAxis_self i), T.orthArea_spanAxis_self i]
/-- Over `ℚ` (`n ≠ 0`), the sum of rook counts in `T` and `T.auxiliary i` equals
`(T.volume + (T.auxiliary i).volume) / n`. -/
theorem ratCast_card_rooks_inter_add_auxiliary [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    (i : Fin d) : ((L.rooks ∩ T.cells).card : ℚ) + ((L.rooks ∩ (T.auxiliary i).cells).card : ℚ) =
      ((T.volume : ℚ) + ((T.auxiliary i).volume : ℚ)) / (n : ℚ) := by
  rw [← Nat.cast_add, L.card_rooks_inter_add_auxiliary T i, ← Nat.cast_add,
    T.volume_add_volume_auxiliary i, T.volume_spanAxis i, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]

/-- Division-free rook distribution identity over `ℤ` for `T.flip I` and `T`. -/
theorem natCast_mul_card_rooks_inter_flip (L : LatinSuperCube d n) (T : Brick d n)
    (I : Finset (Fin d)) : (n : ℤ) * ((L.rooks ∩ (T.flip I).cells).card : ℤ) =
      ((T.flip I).volume : ℤ) -
        (-1) ^ I.card * ((T.volume : ℤ) - (n : ℤ) * ((L.rooks ∩ T.cells).card : ℤ)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have haux : (T.flip J).auxiliary i = T.flip (insert i J) := by
      rw [Brick.auxiliary_def, Brick.flip_flip]; congr 1; ext k
      by_cases hki : k = i <;> simp [Finset.mem_symmDiff, hki, hi]
    have hsum := L.card_rooks_inter_add_auxiliary (T.flip J) i
    have hvol : (T.flip J).volume + ((T.flip J).auxiliary i).volume =
        (T.flip J).orthArea i * n := by
      rw [(T.flip J).volume_add_volume_auxiliary i, (T.flip J).volume_spanAxis i]
    rw [haux] at hsum hvol
    have h2 := congrArg (Nat.cast (R := ℤ)) (hsum ▸ hvol.symm); push_cast at h2
    have hrel : (n : ℤ) * ((L.rooks ∩ (T.flip (insert i J)).cells).card : ℤ) =
        ((T.flip J).volume : ℤ) + ((T.flip (insert i J)).volume : ℤ) -
          (n : ℤ) * ((L.rooks ∩ (T.flip J).cells).card : ℤ) :=
      eq_sub_of_add_eq' (by rw [← h2]; ring)
    rw [hrel, ih, Finset.card_insert_of_notMem hi, pow_succ]; ring
/-- Over `ℚ` (`n ≠ 0`), rook count in `T.flip I` in terms of `V(T.flip I)`, `V(T)`, and `c_0`. -/
theorem card_rooks_inter_flip_eq [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    (I : Finset (Fin d)) : ((L.rooks ∩ (T.flip I).cells).card : ℚ) =
      (((T.flip I).volume : ℚ) - (-1 : ℚ) ^ I.card * (T.volume : ℚ)) / (n : ℚ) +
        (-1 : ℚ) ^ I.card * ((L.rooks ∩ T.cells).card : ℚ) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h := congrArg (Int.cast (R := ℚ)) (L.natCast_mul_card_rooks_inter_flip T I)
  push_cast at h; field_simp; rw [mul_comm, h]; ring
/-- Second rational form (`n ≠ 0`) of the rook count in `T.flip I`. -/
theorem card_rooks_inter_flip_eq_sub [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    (I : Finset (Fin d)) : ((L.rooks ∩ (T.flip I).cells).card : ℚ) =
      ((T.flip I).volume : ℚ) / (n : ℚ) -
        (-1 : ℚ) ^ I.card * ((T.volume : ℚ) / (n : ℚ) - ((L.rooks ∩ T.cells).card : ℚ)) := by
  rw [L.card_rooks_inter_flip_eq T I]; ring
/-- Alternating invariance of `V(T) / n - |L.rooks ∩ T.cells|` under `Brick.flip` (`n ≠ 0`). -/
theorem pow_neg_one_mul_volume_div_sub_card_rooks [NeZero n] (L : LatinSuperCube d n)
    (T : Brick d n) (I : Finset (Fin d)) :
    (-1 : ℚ) ^ I.card * ((T.volume : ℚ) / (n : ℚ) - ((L.rooks ∩ T.cells).card : ℚ)) =
      ((T.flip I).volume : ℚ) / (n : ℚ) - ((L.rooks ∩ (T.flip I).cells).card : ℚ) := by
  rw [L.card_rooks_inter_flip_eq_sub T I]; ring

end Distribution

/-! ### Density, standard density, deflection, Main Theorem, and prime-order corollary -/

section DensityAndDeflection
variable {d n : ℕ}

/-- Rook density `|L.rooks ∩ X| / |X|` of a cell set `X` in `L : LatinSuperCube d n` over `ℚ`. -/
def density (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) : ℚ :=
  ((L.rooks ∩ X).card : ℚ) / (X.card : ℚ)
lemma density_def (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) :
    L.density X = ((L.rooks ∩ X).card : ℚ) / (X.card : ℚ) := rfl
/-- For `1 ≤ d` and `n ≠ 0`, the rook density of `Finset.univ` equals `1 / n`. -/
theorem density_univ (hd : 1 ≤ d) [NeZero n] (L : LatinSuperCube d n) :
    L.density Finset.univ = 1 / (n : ℚ) := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpow : n ^ d = n ^ (d - 1) * n := by conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ]
  rw [density_def, Finset.inter_univ, L.card_rooks, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, hpow]; push_cast; field_simp

/-- A nonempty cell set `X` has standard density in `L` when `L.density X = 1 / n`. -/
def HasStandardDensity (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) : Prop :=
  X.Nonempty ∧ L.density X = 1 / (n : ℚ)
lemma hasStandardDensity_def (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) :
    L.HasStandardDensity X = (X.Nonempty ∧ L.density X = 1 / (n : ℚ)) := rfl
@[simp, grind =] lemma hasStandardDensity_iff {L : LatinSuperCube d n}
    {X : Finset (Fin d → Fin n)} :
    L.HasStandardDensity X ↔ X.Nonempty ∧ L.density X = 1 / (n : ℚ) := Iff.rfl
/-- Deflection `|X| / n - |L.rooks ∩ X|` of a cell set `X` from standard rook density in `L`. -/
def deflection (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) : ℚ :=
  (X.card : ℚ) / (n : ℚ) - ((L.rooks ∩ X).card : ℚ)
lemma deflection_def (L : LatinSuperCube d n) (X : Finset (Fin d → Fin n)) :
    L.deflection X = (X.card : ℚ) / (n : ℚ) - ((L.rooks ∩ X).card : ℚ) := rfl
lemma deflection_cells (L : LatinSuperCube d n) (T : Brick d n) :
    L.deflection T.cells = (T.volume : ℚ) / (n : ℚ) - ((L.rooks ∩ T.cells).card : ℚ) := rfl
/-- For `n ≠ 0`, a nonempty cell set `X` has standard density iff `L.deflection X = 0`. -/
theorem hasStandardDensity_iff_deflection_eq_zero [NeZero n] {L : LatinSuperCube d n}
    {X : Finset (Fin d → Fin n)} (hX : X.Nonempty) :
    L.HasStandardDensity X ↔ L.deflection X = 0 := by
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hXc : (X.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hX.card_ne_zero
  rw [hasStandardDensity_iff, and_iff_right hX, density_def, deflection_def,
    div_eq_div_iff hXc hn, sub_eq_zero, div_eq_iff hn, one_mul]; exact eq_comm
/-- For `n ≠ 0`, `|L.rooks ∩ (T.flip I).cells| = V(T.flip I) / n - (-1) ^ |I| * L.deflection T`. -/
theorem card_rooks_inter_flip_eq_sub_deflection [NeZero n] (L : LatinSuperCube d n)
    (T : Brick d n) (I : Finset (Fin d)) : ((L.rooks ∩ (T.flip I).cells).card : ℚ) =
      ((T.flip I).volume : ℚ) / (n : ℚ) - (-1 : ℚ) ^ I.card * L.deflection T.cells :=
  L.card_rooks_inter_flip_eq_sub T I
/-- For `n ≠ 0`, `L.deflection (T.flip I).cells = (-1) ^ I.card * L.deflection T.cells`. -/
theorem deflection_flip [NeZero n] (L : LatinSuperCube d n) (T : Brick d n) (I : Finset (Fin d)) :
    L.deflection (T.flip I).cells = (-1 : ℚ) ^ I.card * L.deflection T.cells :=
  (L.pow_neg_one_mul_volume_div_sub_card_rooks T I).symm
/-- When `I.card` is even (`n ≠ 0`), `T.flip I` has the same deflection as `T`. -/
theorem deflection_flip_of_even [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    {I : Finset (Fin d)} (hI : Even I.card) :
    L.deflection (T.flip I).cells = L.deflection T.cells := by
  rw [L.deflection_flip T I, hI.neg_one_pow, one_mul]
/-- When `I.card` is odd (`n ≠ 0`), `T.flip I` has opposite deflection `-L.deflection T.cells`. -/
theorem deflection_flip_of_odd [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    {I : Finset (Fin d)} (hI : Odd I.card) :
    L.deflection (T.flip I).cells = -L.deflection T.cells := by
  rw [L.deflection_flip T I, hI.neg_one_pow, neg_one_mul]
@[simp] theorem deflection_auxiliary [NeZero n] (L : LatinSuperCube d n) (T : Brick d n)
    (i : Fin d) : L.deflection (T.auxiliary i).cells = -L.deflection T.cells := by
  simp [Brick.auxiliary_def, L.deflection_flip]
/-- Every `n`-brick (`n ≠ 0`) has deflection `0`. -/
theorem deflection_eq_zero_of_isNBrick [NeZero n] (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.IsNBrick) : L.deflection T.cells = 0 := by
  rw [deflection_cells, L.ratCast_card_rooks_inter_of_isNBrick hT, sub_self]
/-- For `n ≠ 0` and nonempty `T` and `T.flip I`, `T.flip I` has standard density iff `T` does. -/
theorem hasStandardDensity_flip_iff [NeZero n] {L : LatinSuperCube d n} {T : Brick d n}
    (hT : T.cells.Nonempty) {I : Finset (Fin d)} (hTI : (T.flip I).cells.Nonempty) :
    L.HasStandardDensity (T.flip I).cells ↔ L.HasStandardDensity T.cells := by
  rw [hasStandardDensity_iff_deflection_eq_zero hTI, hasStandardDensity_iff_deflection_eq_zero hT,
    L.deflection_flip T I, mul_eq_zero]
  simp [show (-1 : ℚ) ^ I.card ≠ 0 from pow_ne_zero _ (by norm_num)]
/-- Standard density propagates from `T.cells` to every part of `T.finpartition` (`n ≠ 0`). -/
theorem hasStandardDensity_of_mem_parts_finpartition [NeZero n] {L : LatinSuperCube d n}
    {T : Brick d n} (hStd : L.HasStandardDensity T.cells) {U : Finset (Fin d → Fin n)}
    (hU : U ∈ (T.finpartition hStd.1).parts) : L.HasStandardDensity U := by
  obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp (T.parts_finpartition hStd.1 ▸ hU)
  exact (hasStandardDensity_flip_iff hStd.1
    ((T.cells_flip_nonempty_iff hStd.1).mpr (Finset.mem_powerset.mp hI))).mpr hStd
/-- Every nonempty non-real brick is an `n`-brick of standard density `1 / n`. -/
theorem hasStandardDensity_of_not_isReal (L : LatinSuperCube d n) {T : Brick d n}
    (hT : T.cells.Nonempty) (hNR : ¬ T.IsReal) : L.HasStandardDensity T.cells := by
  have hN : T.IsNBrick := (Brick.isNBrick_iff_not_isReal (Brick.cells_nonempty_iff.mp hT)).mpr hNR
  have ⟨i, _⟩ := hN; have ⟨x, _⟩ := hT; have : NeZero n := ⟨Nat.ne_of_gt (x i).pos⟩
  exact (hasStandardDensity_iff_deflection_eq_zero hT).mpr (L.deflection_eq_zero_of_isNBrick hN)
/-- Every brick in the partition generated by a nonempty non-real brick has standard density. -/
theorem hasStandardDensity_parts_finpartition_of_not_isReal (L : LatinSuperCube d n)
    {T : Brick d n} (hT : T.cells.Nonempty) (hNR : ¬ T.IsReal) {U : Finset (Fin d → Fin n)}
    (hU : U ∈ (T.finpartition hT).parts) : L.HasStandardDensity U := by
  have ⟨i, _⟩ := (Brick.isNBrick_iff_not_isReal (Brick.cells_nonempty_iff.mp hT)).mpr hNR
  have ⟨x, _⟩ := hT; have : NeZero n := ⟨Nat.ne_of_gt (x i).pos⟩
  exact L.hasStandardDensity_of_mem_parts_finpartition
    (L.hasStandardDensity_of_not_isReal hT hNR) hU

private lemma exists_dvd_of_prime_dvd_prod {ι : Type*} (s : Finset ι) {p : ℕ} (hp : Nat.Prime p)
    (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at h
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul] at h
    exact h.elim (fun hpa ↦ ⟨a, Finset.mem_insert_self a t, hpa⟩) fun hpt ↦ by
      obtain ⟨b, hb, hpb⟩ := ih hpt; exact ⟨b, Finset.mem_insert_of_mem hb, hpb⟩
/-- When `n` is prime, every real brick `T` has nonzero deflection `L.deflection T.cells ≠ 0`. -/
theorem deflection_ne_zero_of_prime_of_isReal (L : LatinSuperCube d n) (hp : Nat.Prime n)
    {T : Brick d n} (hT : T.IsReal) : L.deflection T.cells ≠ 0 := by
  intro h0; have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [deflection_cells, sub_eq_zero, div_eq_iff hn, ← Nat.cast_mul, Nat.cast_inj] at h0
  obtain ⟨i, -, hi⟩ := exists_dvd_of_prime_dvd_prod Finset.univ hp T.edge
    (by rw [← T.volume_eq_prod_edge, h0]; exact dvd_mul_left n _)
  have ⟨hpos, hlt⟩ := hT i; have := Nat.le_of_dvd hpos hi; omega
/-- When `n` is prime, no real brick has standard density `1 / n`. -/
theorem not_hasStandardDensity_of_prime_of_isReal (L : LatinSuperCube d n) (hp : Nat.Prime n)
    {T : Brick d n} (hT : T.IsReal) : ¬ L.HasStandardDensity T.cells := by
  intro hStd; have : NeZero n := ⟨hp.ne_zero⟩
  exact L.deflection_ne_zero_of_prime_of_isReal hp hT
    ((hasStandardDensity_iff_deflection_eq_zero hT.cells_nonempty).mp hStd)

end DensityAndDeflection
end LatinSuperCube

end Papers.arxiv_2208_04113
