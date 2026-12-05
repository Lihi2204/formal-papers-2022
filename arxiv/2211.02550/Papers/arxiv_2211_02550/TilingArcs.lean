module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs

/-!
# Canonical Step-`r` Tile API and Connected-Component Arc Bijection

This module develops canonical representations of step-`r` arithmetic-progression tiles and proves
the connected-component bijection between step-`r` tilings of `{1, ..., n}` and subsets of
width-`r` arcs `Fin (n - r)` (`main.tex:188-211`).

## Source correspondence

- `main.tex:188-211`: connected-component bijection (`stepRTilingEquivArcSubset`,
  `card_stepRTilingEquivArcSubset`).
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### Canonical representation of step-`r` tiles -/

/-- Any step-`r` tile is nonempty. -/
theorem isStepRTile_nonempty {r : ℕ} {I : Finset ℕ} (hI : IsStepRTile r I) : I.Nonempty := by
  rcases isStepRTile_iff.mp hI with ⟨a, k, _, hk, rfl⟩
  exact ⟨a, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩⟩

/-- Every part of a step-`r` tiling is a step-`r` tile. -/
theorem isStepRTiling_mem {r n : ℕ} {T : Finpartition (Finset.Icc 1 n)}
    (hT : IsStepRTiling r n T) {I : Finset ℕ} (hI : I ∈ T.parts) : IsStepRTile r I :=
  isStepRTiling_iff.mp hT I hI

/-- When `1 ≤ r`, `j ↦ a + j * r` is injective. -/
theorem stepMap_injective {a r : ℕ} (hr : 1 ≤ r) :
    Function.Injective (fun j : ℕ ↦ a + j * r) := by
  intro j₁ j₂ h
  exact Nat.eq_of_mul_eq_mul_right hr (Nat.add_left_cancel h)

/-- For `1 ≤ r`, a nonempty finite set `I ⊆ ℕ` is a step-`r` tile iff its minimum is at least `1`
and `I` is the arithmetic progression of length `I.card` and step `r` starting at `I.min'`. -/
theorem isStepRTile_iff_eq_image {r : ℕ} (hr : 1 ≤ r) {I : Finset ℕ} (hI : I.Nonempty) :
    IsStepRTile r I ↔
      1 ≤ I.min' hI ∧ I = (Finset.range I.card).image (fun j ↦ I.min' hI + j * r) := by
  constructor
  · intro h
    rcases isStepRTile_iff.mp h with ⟨a, k, ha, hk, rfl⟩
    have hinj : Function.Injective (fun j : ℕ ↦ a + j * r) := stepMap_injective hr
    have hcard : ((Finset.range k).image (fun j ↦ a + j * r)).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hmin : ((Finset.range k).image (fun j ↦ a + j * r)).min' hI = a := by
      rw [Finset.min'_eq_iff]
      refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩, ?_⟩
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, _, rfl⟩
      omega
    rw [hcard, hmin]
    exact ⟨ha, rfl⟩
  · rintro ⟨ha, heq⟩
    exact isStepRTile_iff.mpr ⟨I.min' hI, I.card, ha, hI.card_pos, heq⟩

/-- Membership characterization for a step-`r` tile when `1 ≤ r`. -/
theorem mem_isStepRTile_iff {r : ℕ} (hr : 1 ≤ r) {I : Finset ℕ} (hI : IsStepRTile r I) {x : ℕ} :
    x ∈ I ↔ ∃ j < I.card, x = I.min' (isStepRTile_nonempty hI) + j * r := by
  have hne := isStepRTile_nonempty hI
  have heq := ((isStepRTile_iff_eq_image hr hne).mp hI).2
  conv_lhs => rw [heq]
  simp only [Finset.mem_image, Finset.mem_range, eq_comm]

/-- Minimum element of any step-`r` tile is at least `1`. -/
theorem isStepRTile_min_ge_one {r : ℕ} {I : Finset ℕ} (hI : IsStepRTile r I) :
    1 ≤ I.min' (isStepRTile_nonempty hI) := by
  rcases isStepRTile_iff.mp hI with ⟨a, k, ha, hk, rfl⟩
  have hne := isStepRTile_nonempty hI
  have ha_mem : a ∈ (Finset.range k).image (fun j ↦ a + j * r) :=
    Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
  have hle := Finset.min'_le _ a ha_mem
  have hm := Finset.min'_mem _ hne
  rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
  omega

/-- All elements of a step-`r` tile lie in the same `(· - 1) % r` residue class. -/
theorem isStepRTile_mod_eq {r : ℕ} (hr : 1 ≤ r) {I : Finset ℕ} (hI : IsStepRTile r I)
    {x y : ℕ} (hx : x ∈ I) (hy : y ∈ I) : (x - 1) % r = (y - 1) % r := by
  rcases (mem_isStepRTile_iff hr hI).mp hx with ⟨jx, _, rfl⟩
  rcases (mem_isStepRTile_iff hr hI).mp hy with ⟨jy, _, rfl⟩
  have ha : 1 ≤ I.min' (isStepRTile_nonempty hI) := isStepRTile_min_ge_one hI
  have h1 : I.min' (isStepRTile_nonempty hI) + jx * r - 1 =
      (I.min' (isStepRTile_nonempty hI) - 1) + jx * r := by omega
  have h2 : I.min' (isStepRTile_nonempty hI) + jy * r - 1 =
      (I.min' (isStepRTile_nonempty hI) - 1) + jy * r := by omega
  rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right]

/-- A nonempty finite set `I ⊆ ℕ` is a step-`1` tile iff `I = Finset.Icc a b` for `1 ≤ a ≤ b`. -/
theorem isStepRTile_one_iff_Icc {I : Finset ℕ} (hI : I.Nonempty) :
    IsStepRTile 1 I ↔ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ I = Finset.Icc a b := by
  constructor
  · intro h
    rcases isStepRTile_iff.mp h with ⟨a, k, ha, hk, rfl⟩
    refine ⟨a, a + k - 1, ha, by omega, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc, mul_one]
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · intro ⟨hax, hxb⟩; exact ⟨x - a, by omega, by omega⟩
  · rintro ⟨a, b, ha, hab, rfl⟩
    refine isStepRTile_iff.mpr ⟨a, b + 1 - a, ha, by omega, ?_⟩
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range, mul_one]
    constructor
    · intro ⟨hax, hxb⟩; exact ⟨x - a, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩; omega

/-- Extensionality of `Finpartition s` via its `part` function. -/
theorem finpartition_eq_of_part_eq {s : Finset ℕ} {P Q : Finpartition s}
    (h : ∀ x ∈ s, P.part x = Q.part x) : P = Q := by
  ext I
  constructor
  · intro hI
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hI
    have hxs : x ∈ s := P.subset hI hx
    have hpx : P.part x = I := P.part_eq_of_mem hI hx
    rw [← hpx, h x hxs]
    exact Q.part_mem.mpr hxs
  · intro hI
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts hI
    have hxs : x ∈ s := Q.subset hI hx
    have hqx : Q.part x = I := Q.part_eq_of_mem hI hx
    rw [← hqx, ← h x hxs]
    exact P.part_mem.mpr hxs

/-! ### Connected-component bijection `stepRTilingEquivArcSubset` -/

private theorem eq_add_mul_of_le_of_mod_eq {r x y : ℕ} (hxy : x ≤ y) (hmod : x % r = y % r) :
    y = x + (y / r - x / r) * r := by
  have hdiv : x / r ≤ y / r := Nat.div_le_div_right hxy
  calc
    y = r * (y / r) + y % r := (Nat.div_add_mod y r).symm
    _ = r * (x / r + (y / r - x / r)) + x % r := by
      rw [hmod, Nat.add_sub_cancel' hdiv]
    _ = (r * (x / r) + x % r) + (y / r - x / r) * r := by ring
    _ = x + (y / r - x / r) * r := by rw [Nat.div_add_mod]

private def arcRel (r n : ℕ) (S : Finset (Fin (n - r))) (x y : ℕ) : Prop :=
  x = y ∨
    (1 ≤ min x y ∧ max x y ≤ n ∧ min x y % r = max x y % r ∧
      ∀ m ∈ Finset.Ico (min x y) (max x y),
        m % r = min x y % r → ∃ i ∈ S, i.1 + 1 = m)

private instance instDecidableRelArcRel (r n : ℕ) (S : Finset (Fin (n - r))) :
    DecidableRel (arcRel r n S) := by
  unfold arcRel
  infer_instance

private theorem arcRel_mod_eq {r n : ℕ} {S : Finset (Fin (n - r))} {x y : ℕ}
    (h : arcRel r n S x y) : x % r = y % r := by
  rcases h with rfl | ⟨_, _, hmod, _⟩
  · rfl
  · rcases le_total x y with hxy | hyx
    · simpa [min_eq_left hxy, max_eq_right hxy] using hmod
    · simpa [min_eq_right hyx, max_eq_left hyx] using hmod.symm

private def arcSetoid (r n : ℕ) (S : Finset (Fin (n - r))) : Setoid ℕ where
  r := arcRel r n S
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        intro x y h
        rcases h with rfl | ⟨h1, h2, hmod, hfor⟩
        · exact Or.inl rfl
        · right
          rw [min_comm, max_comm]
          exact ⟨h1, h2, hmod, hfor⟩
      trans := by
        intro x y z hxy hyz
        by_cases h1 : x = y
        · subst h1; exact hyz
        by_cases h2 : y = z
        · subst h2; exact hxy
        by_cases h3 : x = z
        · exact Or.inl h3
        have hxy' := hxy.resolve_left h1
        have hyz' := hyz.resolve_left h2
        have hmxy : x % r = y % r := arcRel_mod_eq hxy
        have hmyz : y % r = z % r := arcRel_mod_eq hyz
        have hmxz : min x z % r = max x z % r := by
          rcases le_total x z with hxz | hzx
          · simpa [min_eq_left hxz, max_eq_right hxz] using hmxy.trans hmyz
          · simpa [min_eq_right hzx, max_eq_left hzx] using (hmxy.trans hmyz).symm
        right
        refine ⟨by omega, by omega, hmxz, ?_⟩
        intro m hm hmr
        rw [Finset.mem_Ico] at hm
        have hm_x : m % r = x % r := by
          rcases le_total x z with hxz | hzx
          · simpa [min_eq_left hxz] using hmr
          · simpa [min_eq_right hzx, hmxy, hmyz] using hmr
        rcases lt_or_ge m y with hmy | hym
        · rcases le_total x z with hxz | hzx
          · have hlt : x < y := by omega
            refine hxy'.2.2.2 m (Finset.mem_Ico.mpr ⟨?_, ?_⟩) ?_ <;>
              simp [min_eq_left hlt.le, max_eq_right hlt.le, hm_x] <;> omega
          · have hlt : z < y := by omega
            refine hyz'.2.2.2 m (Finset.mem_Ico.mpr ⟨?_, ?_⟩) ?_ <;>
              simp [min_eq_right hlt.le, max_eq_left hlt.le, hm_x, hmxy, hmyz] <;> omega
        · rcases le_total x z with hxz | hzx
          · have hlt : y < z := by omega
            refine hyz'.2.2.2 m (Finset.mem_Ico.mpr ⟨?_, ?_⟩) ?_ <;>
              simp [min_eq_left hlt.le, max_eq_right hlt.le, hm_x, hmxy] <;> omega
          · have hlt : y < x := by omega
            refine hxy'.2.2.2 m (Finset.mem_Ico.mpr ⟨?_, ?_⟩) ?_ <;>
              simp [min_eq_right hlt.le, max_eq_left hlt.le, hm_x, hmxy] <;> omega }

private instance instDecidableRelArcSetoid (r n : ℕ) (S : Finset (Fin (n - r))) :
    DecidableRel (arcSetoid r n S).r :=
  instDecidableRelArcRel r n S

private noncomputable def arcToTiling (r n : ℕ) (hr : 1 ≤ r) (S : Finset (Fin (n - r))) :
    {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T} :=
  ⟨Finpartition.ofSetSetoid (arcSetoid r n S) (Finset.Icc 1 n), by
    rw [isStepRTiling_iff]
    intro I hI
    rw [Finpartition.ofSetSetoid_parts, Finset.mem_image] at hI
    rcases hI with ⟨x, hx, rfl⟩
    have hne : ({b ∈ Finset.Icc 1 n | (arcSetoid r n S).r x b}).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨hx, (arcSetoid r n S).refl x⟩⟩
    set J := {b ∈ Finset.Icc 1 n | (arcSetoid r n S).r x b}
    set a := J.min' hne
    set b := J.max' hne
    have ha_mem : a ∈ J := J.min'_mem hne
    have hb_mem : b ∈ J := J.max'_mem hne
    have hxa : (arcSetoid r n S).r x a := (Finset.mem_filter.mp ha_mem).2
    have hxb : (arcSetoid r n S).r x b := (Finset.mem_filter.mp hb_mem).2
    have hab_rel : arcRel r n S a b := (arcSetoid r n S).trans ((arcSetoid r n S).symm hxa) hxb
    have hab : a ≤ b := J.min'_le b hb_mem
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
    have hbn : b ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
    have hmod_ab : a % r = b % r := arcRel_mod_eq hab_rel
    set k := (b - a) / r + 1
    have hb_eq : b = a + (k - 1) * r := by
      have h1 := eq_add_mul_of_le_of_mod_eq hab hmod_ab
      have hsub : b - a = (b / r - a / r) * r := by omega
      have hdiv : (b - a) / r = b / r - a / r := by
        rw [hsub, Nat.mul_div_cancel _ hr]
      have hk_eq : k - 1 = b / r - a / r := by dsimp [k]; omega
      rw [hk_eq, ← h1]
    refine isStepRTile_iff.mpr ⟨a, k, ha1, Nat.succ_pos _, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, J]
    constructor
    · rintro ⟨⟨hy1, hyn⟩, hxy⟩
      have hay : a ≤ y := J.min'_le y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyn⟩, hxy⟩)
      have hay_rel : arcRel r n S a y := (arcSetoid r n S).trans ((arcSetoid r n S).symm hxa) hxy
      have hmod_ay : a % r = y % r := arcRel_mod_eq hay_rel
      have hy_eq := eq_add_mul_of_le_of_mod_eq hay hmod_ay
      have hyb : y ≤ b := J.le_max' y (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyn⟩, hxy⟩)
      rw [hy_eq, hb_eq] at hyb
      refine ⟨y / r - a / r, ?_, hy_eq.symm⟩
      have hmul : (y / r - a / r) * r ≤ (k - 1) * r := by omega
      have hle : y / r - a / r ≤ k - 1 := Nat.le_of_mul_le_mul_right hmul hr
      have hk1 : 1 ≤ k := Nat.succ_pos _
      omega
    · rintro ⟨j, hj, rfl⟩
      have hj_le : j ≤ k - 1 := by omega
      have ha_le : a ≤ a + j * r := Nat.le_add_right _ _
      have hb_ge : a + j * r ≤ b := by
        rw [hb_eq]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right r hj_le) a
      refine ⟨⟨by omega, by omega⟩, (arcSetoid r n S).trans hxa ?_⟩
      by_cases hj0 : j = 0
      · subst hj0; simp
      · have halt : a < a + j * r := by
          have : 0 < j * r := Nat.mul_pos (Nat.pos_of_ne_zero hj0) hr
          omega
        rcases hab_rel with h_eq | ⟨_, _, _, hfor⟩
        · omega
        · right
          have hmod_aj : a % r = (a + j * r) % r := by simp [Nat.add_mul_mod_self_right]
          refine ⟨by omega, by simp; omega,
            by rw [min_eq_left ha_le, max_eq_right ha_le]; exact hmod_aj, ?_⟩
          intro m hm hmr
          rw [Finset.mem_Ico, min_eq_left ha_le, max_eq_right ha_le] at hm
          rw [min_eq_left ha_le] at hmr
          exact hfor m (Finset.mem_Ico.mpr ⟨by simp [min_eq_left hab, hm.1],
            by simp [max_eq_right hab]; omega⟩) (by simpa [min_eq_left hab] using hmr)⟩

private def tilingToArc (r n : ℕ) (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T}) :
    Finset (Fin (n - r)) :=
  Finset.univ.filter fun i : Fin (n - r) ↦ ∃ I ∈ T.1.parts, i.1 + 1 ∈ I ∧ i.1 + 1 + r ∈ I

/-- Connected-component bijection between step-`r` tilings of `{1, ..., n}` and subsets of
width-`r` arcs `Fin (n - r)` (`main.tex:188-211`). -/
noncomputable def stepRTilingEquivArcSubset (r n : ℕ) (hr : 1 ≤ r) :
    {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T} ≃ Finset (Fin (n - r)) where
  toFun := tilingToArc r n
  invFun := arcToTiling r n hr
  left_inv T := by
    ext1
    refine finpartition_eq_of_part_eq fun x hx ↦ ?_
    set S := tilingToArc r n T
    have hI_mem : T.1.part x ∈ T.1.parts := T.1.part_mem.mpr hx
    have hI_tile : IsStepRTile r (T.1.part x) := isStepRTiling_mem T.2 hI_mem
    have hne := isStepRTile_nonempty hI_tile
    set I := T.1.part x
    set a := I.min' hne
    have hI_sub : I ⊆ Finset.Icc 1 n := T.1.subset hI_mem
    refine Finset.ext fun y ↦ ?_
    dsimp only [arcToTiling]
    rw [Finpartition.mem_part_ofSetSetoid_iff_rel, iff_comm]
    constructor
    · intro hy
      refine ⟨hx, hI_sub hy, ?_⟩
      by_cases hxy : x = y
      · exact Or.inl hxy
      · rcases (mem_isStepRTile_iff hr hI_tile).mp (T.1.mem_part hx) with ⟨jx, _, hxj⟩
        rcases (mem_isStepRTile_iff hr hI_tile).mp hy with ⟨jy, _, hyj⟩
        change x = a + jx * r at hxj
        change y = a + jy * r at hyj
        have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
        have hyn : y ≤ n := (Finset.mem_Icc.mp (hI_sub hy)).2
        have hxn : x ≤ n := (Finset.mem_Icc.mp hx).2
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (hI_sub hy)).1
        have hmod_xy : min x y % r = max x y % r := by
          have hmx : x % r = a % r := by rw [hxj, Nat.add_mul_mod_self_right]
          have hmy : y % r = a % r := by rw [hyj, Nat.add_mul_mod_self_right]
          rcases le_total x y with hle | hle <;> simp [hle, hmx, hmy]
        right
        refine ⟨by omega, by omega, hmod_xy, ?_⟩
        intro m hm hmr
        rw [Finset.mem_Ico] at hm
        have hm_eq := eq_add_mul_of_le_of_mod_eq hm.1 hmr.symm
        set t := m / r - min x y / r
        have hm_lt : m < max x y := hm.2
        have hj_case : min x y = a + min jx jy * r ∧ max x y = a + max jx jy * r := by
          rcases le_total jx jy with hjle | hjle
          · have hxyle : x ≤ y := by
              rw [hxj, hyj]; exact Nat.add_le_add_left (Nat.mul_le_mul_right r hjle) a
            rw [min_eq_left hxyle, max_eq_right hxyle, min_eq_left hjle, max_eq_right hjle]
            exact ⟨hxj, hyj⟩
          · have hyxle : y ≤ x := by
              rw [hxj, hyj]; exact Nat.add_le_add_left (Nat.mul_le_mul_right r hjle) a
            rw [min_eq_right hyxle, max_eq_left hyxle, min_eq_right hjle, max_eq_left hjle]
            exact ⟨hyj, hxj⟩
        have hm_a : m = a + (min jx jy + t) * r := by
          rw [hm_eq, hj_case.1]
          ring
        have hlt_j : min jx jy + t < max jx jy := by
          have hlt_mul : (min jx jy + t) * r < max jx jy * r := by omega
          exact lt_of_mul_lt_mul_right hlt_mul (Nat.zero_le r)
        have hm_mem : m ∈ I :=
          (mem_isStepRTile_iff hr hI_tile).mpr ⟨min jx jy + t, by omega, hm_a⟩
        have hmr_mem : m + r ∈ I := by
          refine (mem_isStepRTile_iff hr hI_tile).mpr ⟨min jx jy + t + 1, by omega, ?_⟩
          rw [hm_a]; ring
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (hI_sub hm_mem)).1
        have hmrn : m + r ≤ n := (Finset.mem_Icc.mp (hI_sub hmr_mem)).2
        have hm_lt_nr : m - 1 < n - r := by omega
        refine ⟨⟨m - 1, hm_lt_nr⟩, ?_, by dsimp; omega⟩
        simp only [S, tilingToArc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨I, hI_mem, by rwa [show m - 1 + 1 = m by omega],
          by rwa [show m - 1 + 1 + r = m + r by omega]⟩
    · rintro ⟨_, _, hrel⟩
      by_cases hxy : x = y
      · rw [← hxy]; exact T.1.mem_part hx
      · have hmod := arcRel_mod_eq hrel
        have hrel' := hrel.resolve_left hxy
        rcases le_total x y with hle | hle
        · have hy_eq := eq_add_mul_of_le_of_mod_eq hle hmod
          set t := y / r - x / r
          have hind : ∀ s ≤ t, x + s * r ∈ I := by
            intro s hs
            induction s with
            | zero => rw [zero_mul, add_zero]; exact T.1.mem_part hx
            | succ s ih =>
              have hus : x + s * r ∈ I := ih (by omega)
              have hum_lt : x + s * r < y := by
                have hlt_mul : s * r < t * r := Nat.mul_lt_mul_of_pos_right hs hr
                omega
              have hmem_Ico : x + s * r ∈ Finset.Ico (min x y) (max x y) :=
                Finset.mem_Ico.mpr ⟨by simp [min_eq_left hle], by simp [max_eq_right hle, hum_lt]⟩
              have hmod_u : (x + s * r) % r = min x y % r := by
                simp [min_eq_left hle, Nat.add_mul_mod_self_right]
              rcases hrel'.2.2.2 (x + s * r) hmem_Ico hmod_u with ⟨i, hiS, hieq⟩
              simp only [S, tilingToArc, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
              rcases hiS with ⟨I', hI', huI', hurI'⟩
              rw [hieq] at huI' hurI'
              have hI_eq : I' = I := T.1.eq_of_mem_parts hI' hI_mem huI' hus
              rw [hI_eq] at hurI'
              rwa [show x + (s + 1) * r = (x + s * r) + r by ring]
          rw [hy_eq]
          exact hind t le_rfl
        · have hx_eq := eq_add_mul_of_le_of_mod_eq hle hmod.symm
          set t := x / r - y / r
          have hind : ∀ s ≤ t, y + (t - s) * r ∈ I := by
            intro s hs
            induction s with
            | zero =>
              rw [Nat.sub_zero, ← hx_eq]
              exact T.1.mem_part hx
            | succ s ih =>
              have hus : y + (t - s) * r ∈ I := ih (by omega)
              set u := y + (t - (s + 1)) * r
              have hu_add : u + r = y + (t - s) * r := by
                have hts : t - s = (t - (s + 1)) + 1 := by omega
                rw [hts]; dsimp [u]; ring
              have hum_lt : u < x := by
                have hlt_mul : (t - (s + 1)) * r < t * r :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hr
                omega
              have hmem_Ico : u ∈ Finset.Ico (min x y) (max x y) :=
                Finset.mem_Ico.mpr ⟨by simp [min_eq_right hle, u],
                  by simp [max_eq_left hle, hum_lt]⟩
              have hmod_u : u % r = min x y % r := by
                simp [min_eq_right hle, u, Nat.add_mul_mod_self_right]
              rcases hrel'.2.2.2 u hmem_Ico hmod_u with ⟨i, hiS, hieq⟩
              simp only [S, tilingToArc, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
              rcases hiS with ⟨I', hI', huI', hurI'⟩
              rw [hieq] at huI' hurI'
              rw [hu_add] at hurI'
              have hI_eq : I' = I := T.1.eq_of_mem_parts hI' hI_mem hurI' hus
              rwa [← hI_eq]
          simpa using hind t le_rfl
  right_inv S := by
    ext i
    simp only [tilingToArc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨I, hI, hi1, hi2⟩
      set T := (arcToTiling r n hr S).1
      have hpart : T.part (i.1 + 1) = I := T.part_eq_of_mem hI hi1
      dsimp only [T, arcToTiling] at hpart
      have hi2' : i.1 + 1 + r ∈ (Finpartition.ofSetSetoid (arcSetoid r n S) (Finset.Icc 1 n)).part
          (i.1 + 1) := by
        rw [hpart]; exact hi2
      have hrel : (arcSetoid r n S).r (i.1 + 1) (i.1 + 1 + r) :=
        ((Finpartition.mem_part_ofSetSetoid_iff_rel (Finset.Icc 1 n)
          (s := arcSetoid r n S) (a := i.1 + 1) (b := i.1 + 1 + r)).mp hi2').2.2
      have hne : i.1 + 1 ≠ i.1 + 1 + r := by omega
      have hrel' := hrel.resolve_left hne
      have hle : i.1 + 1 ≤ i.1 + 1 + r := by omega
      have hmem_Ico : i.1 + 1 ∈ Finset.Ico (min (i.1 + 1) (i.1 + 1 + r))
          (max (i.1 + 1) (i.1 + 1 + r)) :=
        Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hmod : (i.1 + 1) % r = min (i.1 + 1) (i.1 + 1 + r) % r := by
        rw [min_eq_left hle]
      rcases hrel'.2.2.2 (i.1 + 1) hmem_Ico hmod with ⟨j, hjS, hjeq⟩
      have hj_eq : j = i := Fin.ext (by omega)
      rwa [← hj_eq]
    · intro hiS
      dsimp only [arcToTiling]
      set T := Finpartition.ofSetSetoid (arcSetoid r n S) (Finset.Icc 1 n)
      have hi1_mem : i.1 + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hi2_mem : i.1 + 1 + r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine ⟨T.part (i.1 + 1), T.part_mem.mpr hi1_mem, T.mem_part hi1_mem, ?_⟩
      dsimp only [T]
      rw [Finpartition.mem_part_ofSetSetoid_iff_rel]
      refine ⟨hi1_mem, hi2_mem, ?_⟩
      right
      have hle : i.1 + 1 ≤ i.1 + 1 + r := by omega
      refine ⟨by simp, by simp; omega, by simp, ?_⟩
      intro m hm hmr
      rw [Finset.mem_Ico, min_eq_left hle, max_eq_right hle] at hm
      rw [min_eq_left hle] at hmr
      have hm_eq : m = i.1 + 1 := by
        have h1 := eq_add_mul_of_le_of_mod_eq hm.1 hmr.symm
        have hm_lt : (m / r - (i.1 + 1) / r) * r < r := by omega
        have hdiv0 : m / r - (i.1 + 1) / r = 0 := by
          by_contra hne
          have : 1 ≤ m / r - (i.1 + 1) / r := Nat.pos_of_ne_zero hne
          have : r ≤ (m / r - (i.1 + 1) / r) * r := Nat.le_mul_of_pos_left r this
          omega
        rw [hdiv0, zero_mul, add_zero] at h1
        exact h1
      exact ⟨i, hiS, hm_eq.symm⟩

/-- Membership characterization for `stepRTilingEquivArcSubset`. -/
theorem mem_stepRTilingEquivArcSubset_iff {r n : ℕ} (hr : 1 ≤ r)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T}) (i : Fin (n - r)) :
    i ∈ stepRTilingEquivArcSubset r n hr T ↔
      ∃ I ∈ T.1.parts, i.1 + 1 ∈ I ∧ i.1 + 1 + r ∈ I := by
  simp [stepRTilingEquivArcSubset, tilingToArc]

/-- Cardinality of the arc subset corresponding to a step-`r` tiling: `#S = n - #T.parts`. -/
theorem card_stepRTilingEquivArcSubset (r n : ℕ) (hr : 1 ≤ r)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T}) :
    (stepRTilingEquivArcSubset r n hr T).card = n - T.1.parts.card := by
  set S := stepRTilingEquivArcSubset r n hr T
  have hmaps :
      (S : Set (Fin (n - r))).MapsTo (fun i : Fin (n - r) ↦ T.1.part (i.1 + 1)) T.1.parts := by
    intro i _
    exact T.1.part_mem.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  have hpart : ∀ I ∈ T.1.parts,
      ({i ∈ S | T.1.part (i.1 + 1) = I}).card = I.card - 1 := by
    intro I hI
    have htile := isStepRTiling_mem T.2 hI
    have hne := isStepRTile_nonempty htile
    set a := I.min' hne
    have hI_sub : I ⊆ Finset.Icc 1 n := T.1.subset hI
    rw [← Finset.card_range (I.card - 1)]
    refine Finset.card_bij (fun (i : Fin (n - r)) _ ↦ (i.1 + 1 - a) / r)
      ?_ ?_ ?_ (t := Finset.range (I.card - 1))
    · intro i hi
      rw [Finset.mem_filter] at hi
      have hi1 : i.1 + 1 ∈ I := (T.1.part_eq_iff_mem hI).mp hi.2
      rw [mem_stepRTilingEquivArcSubset_iff] at hi
      rcases hi.1 with ⟨I', hI', hi1', hi2'⟩
      have hI_eq : I' = I := T.1.eq_of_mem_parts hI' hI hi1' hi1
      rw [hI_eq] at hi2'
      rcases (mem_isStepRTile_iff hr htile).mp hi1 with ⟨j1, _, hj1⟩
      rcases (mem_isStepRTile_iff hr htile).mp hi2' with ⟨j2, hj2, hj2_eq⟩
      have hj2_s : j2 = j1 + 1 := stepMap_injective hr (by linear_combination hj2_eq.symm + hj1)
      have hj1_div : (i.1 + 1 - a) / r = j1 := by
        rw [hj1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr]
      rw [hj1_div, Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      have h1 : i₁.1 + 1 ∈ I := (T.1.part_eq_iff_mem hI).mp hi₁.2
      have h2 : i₂.1 + 1 ∈ I := (T.1.part_eq_iff_mem hI).mp hi₂.2
      rcases (mem_isStepRTile_iff hr htile).mp h1 with ⟨j1, _, hj1⟩
      rcases (mem_isStepRTile_iff hr htile).mp h2 with ⟨j2, _, hj2⟩
      have hj_eq : j1 = j2 := by
        rw [hj1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr,
          hj2, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr] at heq
        exact heq
      subst hj_eq
      exact Fin.ext (by omega)
    · intro j hj
      rw [Finset.mem_range] at hj
      have hm_mem : a + j * r ∈ I := (mem_isStepRTile_iff hr htile).mpr ⟨j, by omega, rfl⟩
      have hmr_mem : a + (j + 1) * r ∈ I :=
        (mem_isStepRTile_iff hr htile).mpr ⟨j + 1, by omega, rfl⟩
      have hm1 : 1 ≤ a + j * r := (Finset.mem_Icc.mp (hI_sub hm_mem)).1
      have hmrn : a + (j + 1) * r ≤ n := (Finset.mem_Icc.mp (hI_sub hmr_mem)).2
      have h_add : a + (j + 1) * r = a + j * r + r := by ring
      have h_lt_nr : a + j * r - 1 < n - r := by omega
      refine ⟨⟨a + j * r - 1, h_lt_nr⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨(mem_stepRTilingEquivArcSubset_iff hr T _).mpr ⟨I, hI, ?_, ?_⟩, ?_⟩
        · dsimp; rwa [show a + j * r - 1 + 1 = a + j * r by omega]
        · dsimp; rwa [show a + j * r - 1 + 1 + r = a + (j + 1) * r by omega]
        · exact T.1.part_eq_of_mem hI (by dsimp; rwa [show a + j * r - 1 + 1 = a + j * r by omega])
      · dsimp
        rw [show a + j * r - 1 + 1 = a + j * r by omega,
          Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr]
  rw [hfib, Finset.sum_congr rfl hpart]
  have hsum_card : ∑ I ∈ T.1.parts, I.card = n := by
    have hs := T.1.sum_card_parts
    simpa [Nat.card_Icc] using hs
  have hsum_add :
      (∑ I ∈ T.1.parts, (I.card - 1)) + T.1.parts.card = ∑ I ∈ T.1.parts, I.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hpos : 1 ≤ I.card := (T.1.nonempty_of_mem_parts hI).card_pos
    omega
  omega

/-- Inverse-direction cardinality formula for `stepRTilingEquivArcSubset`. -/
theorem card_parts_stepRTilingEquivArcSubset_symm (r n : ℕ) (hr : 1 ≤ r)
    (S : Finset (Fin (n - r))) :
    S.card = n - ((stepRTilingEquivArcSubset r n hr).symm S).1.parts.card := by
  have h := card_stepRTilingEquivArcSubset r n hr ((stepRTilingEquivArcSubset r n hr).symm S)
  simpa using h

end Papers.arxiv_2211_02550
