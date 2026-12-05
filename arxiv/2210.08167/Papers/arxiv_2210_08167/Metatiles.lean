module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.RestrictedTilings

/-!
# Metatiles, Gapless Classification, and Finiteness (`arXiv:2210.08167`)

Formalizes cuts and metatiles for restricted-overlap tilings with unit squares and combs, the
trivial metatiles $S$ and $CS^g$, the classification of metatiles for gapless combs (ominoes), and
Lemma 3.1 ($2r \ge q$) characterizing when the set of metatiles is finite.

## Main declarations

- **Cuts, metatiles, and gapless classification**: `HasCut`, `IsMetatile`, `Metatile`,
  `metatilesOfLength`, `one_le_length_metatile`, `squareMetatile`, `isMetatile_squareMetatile`,
  `combAllSquaresMetatile`, `isMetatile_combAllSquaresMetatile`, `metatile_eq_of_gaps_nil`.
- **Lemma 3.1 (`L:2r>=q`)**: `combCells_Ico_lastTooth`,
  `length_le_of_isMetatile_of_le_two_mul_lastTooth`, `chainMetatile`,
  `infinite_metatile_of_two_mul_lastTooth_lt`, `nonempty_fintype_metatile_of_le_two_mul_lastTooth`,
  `finite_metatile_iff_le_two_mul_lastTooth`, `finite_metatile_iff`.

## Source correspondence

Source file: `Comb_01.tex` (`arXiv:2210.08167`):
- Section 3, lines 295–309 (`HasCut`, `IsMetatile`, `Metatile`, `squareMetatile`,
  `combAllSquaresMetatile`, `metatile_eq_of_gaps_nil`).
- Section 3, lines 335–353 (`L:2r>=q`): `length_le_of_isMetatile_of_le_two_mul_lastTooth`,
  `chainMetatile`, `infinite_metatile_of_two_mul_lastTooth_lt`,
  `finite_metatile_iff_le_two_mul_lastTooth`, `finite_metatile_iff`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

/-! ### Cuts, Metatiles, and Trivial Metatiles -/

section MetatileDefs

/-- A restricted-overlap tiling `T : RestrictedOverlapTiling C n` has a cut at `m`
(`1 ≤ m < n`) if every comb in `T` lies entirely on `{1, …, m}` or `{m + 1, …, n}`. -/
def HasCut {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) (m : ℕ) : Prop :=
  1 ≤ m ∧ m < n ∧ ∀ x ∈ T.combStarts, x + C.length - 1 ≤ m ∨ m + 1 ≤ x

/-- Definitional unfolding of `HasCut`. -/
theorem hasCut_def {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) (m : ℕ) :
    HasCut T m = (1 ≤ m ∧ m < n ∧ ∀ x ∈ T.combStarts, x + C.length - 1 ≤ m ∨ m + 1 ≤ x) := by
  rfl

@[simp, grind =] theorem hasCut_iff {C : Comb} {n : ℕ} {T : RestrictedOverlapTiling C n} {m : ℕ} :
    HasCut T m ↔ 1 ≤ m ∧ m < n ∧ ∀ x ∈ T.combStarts, x + C.length - 1 ≤ m ∨ m + 1 ≤ x := by
  rfl

instance instDecidableHasCut {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) (m : ℕ) :
    Decidable (HasCut T m) := decidable_of_iff' _ hasCut_iff

/-- A restricted-overlap tiling `T : RestrictedOverlapTiling C n` is a metatile if `1 ≤ n` and
`T` admits no internal cut `1 ≤ m < n`. -/
def IsMetatile {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ HasCut T m

/-- Definitional unfolding of `IsMetatile`. -/
theorem isMetatile_def {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    IsMetatile T = (1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ HasCut T m) := by rfl

@[simp, grind =] theorem isMetatile_iff {C : Comb} {n : ℕ} {T : RestrictedOverlapTiling C n} :
    IsMetatile T ↔ 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ¬ HasCut T m := by rfl

instance instDecidableIsMetatile {C : Comb} {n : ℕ} (T : RestrictedOverlapTiling C n) :
    Decidable (IsMetatile T) :=
  decidable_of_iff (1 ≤ n ∧ ∀ m ∈ Finset.Ico 1 n, ¬ HasCut T m)
    ⟨fun ⟨hn, hm⟩ ↦ isMetatile_iff.mpr ⟨hn, fun m h1 hlt ↦ hm m (Finset.mem_Ico.mpr ⟨h1, hlt⟩)⟩,
      fun h ↦ ⟨(isMetatile_iff.mp h).1, fun m hm ↦
        (isMetatile_iff.mp h).2 m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2⟩⟩

/-- The type of all metatiles of arbitrary positive length for comb `C`. -/
abbrev Metatile (C : Comb) : Type :=
  Σ n : ℕ, {T : RestrictedOverlapTiling C n // IsMetatile T}

/-- The finite set of all metatiles of length `l` for comb `C`. -/
def metatilesOfLength (C : Comb) (l : ℕ) : Finset (RestrictedOverlapTiling C l) :=
  (tilingsOfBoard C l).filter IsMetatile

/-- Definitional unfolding of `metatilesOfLength`. -/
theorem metatilesOfLength_def (C : Comb) (l : ℕ) :
    metatilesOfLength C l = (tilingsOfBoard C l).filter IsMetatile := by rfl

@[simp, grind =] theorem mem_metatilesOfLength {C : Comb} {l : ℕ}
    {T : RestrictedOverlapTiling C l} : T ∈ metatilesOfLength C l ↔ IsMetatile T := by
  simp [metatilesOfLength]

@[simp] theorem metatilesOfLength_zero (C : Comb) : metatilesOfLength C 0 = ∅ := by ext T; simp

/-- Every metatile has positive length (`1 ≤ M.1`). -/
theorem one_le_length_metatile {C : Comb} (M : Metatile C) : 1 ≤ M.1 := M.2.2.1

/-- The trivial single-square metatile `S` of length `1` containing zero combs. -/
def squareMetatile (C : Comb) : RestrictedOverlapTiling C 1 :=
  RestrictedOverlapTiling.allSquares C 1

@[simp] theorem combStarts_squareMetatile (C : Comb) : (squareMetatile C).combStarts = ∅ := by
  rw [squareMetatile, RestrictedOverlapTiling.combStarts_allSquares]
@[simp] theorem squares_squareMetatile (C : Comb) : (squareMetatile C).squares = {1} := by
  rw [squareMetatile, RestrictedOverlapTiling.squares_allSquares]; simp
@[simp] theorem numCombs_squareMetatile (C : Comb) : (squareMetatile C).numCombs = 0 := by
  simp [RestrictedOverlapTiling.numCombs_def]

/-- `squareMetatile C` is a metatile. -/
theorem isMetatile_squareMetatile (C : Comb) : IsMetatile (squareMetatile C) :=
  isMetatile_iff.mpr ⟨le_rfl, fun _ h1 hlt ↦ (by omega : False).elim⟩

/-- The trivial comb-with-squares metatile `CS^g` of length `C.length`. -/
def combAllSquaresMetatile (C : Comb) : RestrictedOverlapTiling C C.length where
  combStarts := {1}
  squares := Finset.Icc 1 C.length \ C.cells.image (· + 1)
  combStarts_subset x hx := by
    rw [Finset.mem_singleton] at hx; subst hx; exact ⟨le_rfl, by have := C.length_pos; omega⟩
  squares_subset := Finset.sdiff_subset
  combStarts_sepFree := isSepFree_singleton _ _
  squares_disjoint_combs j hj x hx c hc _ := by
    rw [Finset.mem_singleton] at hx; subst hx
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_image.mpr ⟨c, hc, by omega⟩)
  cover := by
    rw [Finset.singleton_biUnion, Finset.sdiff_union_of_subset]; intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by have := C.lt_length_of_mem_cells hc; omega⟩

@[simp] theorem combStarts_combAllSquaresMetatile (C : Comb) :
    (combAllSquaresMetatile C).combStarts = {1} := by rfl
@[simp] theorem numCombs_combAllSquaresMetatile (C : Comb) :
    (combAllSquaresMetatile C).numCombs = 1 := by simp [RestrictedOverlapTiling.numCombs_def]

/-- `combAllSquaresMetatile C` is a metatile. -/
theorem isMetatile_combAllSquaresMetatile (C : Comb) : IsMetatile (combAllSquaresMetatile C) := by
  refine isMetatile_iff.mpr ⟨C.length_pos, fun m hm1 hm_lt hcut ↦ ?_⟩
  rcases (hasCut_iff.mp hcut).2.2 1 (by simp) with hle | hge <;> omega

private lemma eq_omino_of_gaps_nil {C : Comb} (hg : C.gaps = []) :
    C = Comb.omino C.length C.length_pos := by
  have hlen : C.teeth.length = 1 := by have := C.gaps_length; rw [hg] at this; exact this.symm
  rcases List.length_eq_one_iff.mp hlen with ⟨w, hw⟩
  have hCw : C.length = w := by rw [Comb.length_def, hw, hg]; simp
  ext <;> simp [hw, hg, hCw]

private lemma one_mem_combStarts_of_isMetatile {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (hne : T.combStarts.Nonempty) :
    1 ∈ T.combStarts := by
  let x₀ := T.combStarts.min' hne; have hx₀ := Finset.min'_mem _ hne
  by_cases hx1 : x₀ = 1
  · exact hx1 ▸ hx₀
  · have := (T.combStarts_subset x₀ hx₀).1; have := (T.combStarts_subset x₀ hx₀).2
    have := C.length_pos
    exact ((isMetatile_iff.mp hT).2 (x₀ - 1) (by omega) (by omega)
      (hasCut_iff.mpr ⟨by omega, by omega,
        fun x hx ↦ Or.inr (by have := Finset.min'_le _ x hx; omega)⟩)).elim

private lemma length_one_of_combStarts_empty {C : Comb} {n : ℕ}
    {T : RestrictedOverlapTiling C n} (hT : IsMetatile T) (h0 : T.combStarts = ∅) : n = 1 := by
  by_contra hne; have hn2 : 1 < n := by have := (isMetatile_iff.mp hT).1; omega
  exact (isMetatile_iff.mp hT).2 1 le_rfl hn2 (hasCut_iff.mpr ⟨le_rfl, hn2, by simp [h0]⟩)

/-- If `C` has no gaps (`C.gaps = []`, so `C` is an omino), then the only metatiles are
`squareMetatile C` and `combAllSquaresMetatile C`. -/
theorem metatile_eq_of_gaps_nil {C : Comb} (hg : C.gaps = []) (M : Metatile C) :
    M = ⟨1, squareMetatile C, isMetatile_squareMetatile C⟩ ∨
      M = ⟨C.length, combAllSquaresMetatile C, isMetatile_combAllSquaresMetatile C⟩ := by
  rcases M with ⟨n, T, hT⟩
  have hcells : C.cells = Finset.range C.length := by
    conv_lhs => rw [eq_omino_of_gaps_nil hg]; rw [Comb.cells_omino]
  by_cases hcomb : T.combStarts = ∅
  · have hn1 := length_one_of_combStarts_empty hT hcomb; subst hn1
    exact Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (RestrictedOverlapTiling.ext_combStarts (by simpa using hcomb)))))
  · have h1_mem := one_mem_combStarts_of_isMetatile hT (Finset.nonempty_iff_ne_empty.mpr hcomb)
    have hgt : ∀ y ∈ T.combStarts, y ≠ 1 → C.length < y := fun y hy hy1 ↦ by
      have hy_ge : 1 ≤ y := (T.combStarts_subset y hy).1
      have hsep := isSepFree_iff.mp T.combStarts_sepFree 1 h1_mem y hy (by omega)
      rw [mem_setOfComb, hcells, Finset.mem_range] at hsep
      by_contra hle; exact hsep ⟨by omega, by omega⟩
    have honly : T.combStarts = {1} := Finset.eq_singleton_iff_unique_mem.mpr ⟨h1_mem, fun y hy ↦ by
      by_contra hy1; have := hgt y hy hy1; have := (T.combStarts_subset y hy).2
      have := C.length_pos
      exact (isMetatile_iff.mp hT).2 C.length C.length_pos (by omega)
        (hasCut_iff.mpr ⟨C.length_pos, by omega,
          fun x hx ↦ if hx1 : x = 1 then Or.inl (by omega) else Or.inr (hgt x hx hx1)⟩)⟩
    have hn_len : n = C.length := by
      have := (T.combStarts_subset 1 h1_mem).2; by_contra hne_len
      exact (isMetatile_iff.mp hT).2 C.length C.length_pos (by omega)
        (hasCut_iff.mpr ⟨C.length_pos, by omega, fun x hx ↦ by
          rw [honly, Finset.mem_singleton] at hx; subst hx; exact Or.inl (by omega)⟩)
    subst hn_len; exact Or.inr (Sigma.ext rfl (heq_of_eq (Subtype.ext
      (RestrictedOverlapTiling.ext_combStarts honly))))

end MetatileDefs

/-! ### Finiteness Characterization (Lemma 3.1) -/

section FinitenessCharacterization

/-- The rightmost tooth width `C.lastTooth` never exceeds `C.length`. -/
theorem lastTooth_le_length (C : Comb) : C.lastTooth ≤ C.length := by
  induction C using Comb.inductionOn with
  | omino _ _ => simp
  | cons w g _ _ C' ih => simp only [Comb.cons_length, Comb.cons_lastTooth]; omega

/-- All cells in `[C.length - C.lastTooth, C.length)` belong to `C.cells` (the final tooth). -/
theorem mem_cells_of_mem_Ico_lastTooth {C : Comb} {c : ℕ}
    (hc1 : C.length - C.lastTooth ≤ c) (hc2 : c < C.length) : c ∈ C.cells := by
  induction C using Comb.inductionOn generalizing c with
  | omino w _ => simpa using hc2
  | cons w g _ _ C' ih =>
    have hle := lastTooth_le_length C'
    simp only [Comb.cons_length, Comb.cons_lastTooth] at hc1 hc2
    rw [Comb.cells_cons, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨c - (w + g), ih (by omega) (by omega), by omega⟩

/-- If `C` has at least one gap, then `C.lastTooth + 2 ≤ C.length`. -/
theorem lastTooth_add_two_le_length_of_gaps_ne_nil {C : Comb} (hg : C.gaps ≠ []) :
    C.lastTooth + 2 ≤ C.length := by
  induction C using Comb.inductionOn with
  | omino _ _ => simp at hg
  | cons w g hw hg' C' _ =>
    have hle := lastTooth_le_length C'
    simp only [Comb.cons_length, Comb.cons_lastTooth]; omega

/-- If `C` has at least one gap, the cell `C.length - 1 - C.lastTooth` immediately preceding the
final tooth is empty (`∉ C.cells`). -/
theorem length_sub_one_sub_lastTooth_notMem_cells {C : Comb} (hg : C.gaps ≠ []) :
    C.length - 1 - C.lastTooth ∉ C.cells := by
  induction C using Comb.inductionOn with
  | omino _ _ => simp at hg
  | cons w g hw hg' C' ih =>
    by_cases hC' : C'.gaps = []
    · have hlen1 : C'.teeth.length = 1 := by
        have := C'.gaps_length; rw [hC'] at this; exact this.symm
      rcases List.length_eq_one_iff.mp hlen1 with ⟨r, hr⟩
      have hCr : C'.length = r := by rw [Comb.length_def, hr, hC']; simp
      have hClr : C'.lastTooth = r := by simp [Comb.lastTooth_def, hr]
      simp only [Comb.cons_length, Comb.cons_lastTooth, Comb.cells_cons, Finset.mem_union,
        Finset.mem_range, Finset.mem_image, hCr, hClr]
      rintro (hlt | ⟨c, _, heq⟩) <;> omega
    · have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hC'
      simp only [Comb.cons_length, Comb.cons_lastTooth, Comb.cells_cons, Finset.mem_union,
        Finset.mem_range, Finset.mem_image]
      rintro (hlt | ⟨c, hc, heq⟩)
      · omega
      · exact ih hC' (by rwa [show C'.length - 1 - C'.lastTooth = c by omega])

/-- Combined final-tooth occupancy and preceding-gap emptiness property for any comb `C`. -/
theorem combCells_Ico_lastTooth (C : Comb) :
    (∀ c ∈ Finset.Ico (C.length - C.lastTooth) C.length, c ∈ C.cells) ∧
      (C.gaps ≠ [] → C.length - 1 - C.lastTooth ∉ C.cells) :=
  ⟨fun _ hc ↦ mem_cells_of_mem_Ico_lastTooth (Finset.mem_Ico.mp hc).1 (Finset.mem_Ico.mp hc).2,
    fun hg ↦ length_sub_one_sub_lastTooth_notMem_cells hg⟩

/-- Forward bound of Lemma 3.1 (`L:2r>=q`): when `C.gaps ≠ []` and `C.length - 1 ≤ 2 * C.lastTooth`,
every metatile `M : Metatile C` has length at most `2 * C.length - C.lastTooth`. -/
theorem length_le_of_isMetatile_of_le_two_mul_lastTooth {C : Comb} (hg : C.gaps ≠ [])
    (hle : C.length - 1 ≤ 2 * C.lastTooth) (M : Metatile C) :
    M.1 ≤ 2 * C.length - C.lastTooth := by
  rcases M with ⟨n, T, hT⟩; dsimp only
  have h2 : C.lastTooth + 2 ≤ C.length := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  by_cases hcomb : T.combStarts = ∅
  · have hn1 := length_one_of_combStarts_empty hT hcomb; omega
  · have hne : T.combStarts.Nonempty := Finset.nonempty_iff_ne_empty.mpr hcomb
    have h1_mem := one_mem_combStarts_of_isMetatile hT hne
    set B := C.length - C.lastTooth
    have hbound_starts : ∀ x ∈ T.combStarts, x ≤ B := by
      by_contra hnot; push Not at hnot
      let Sgt := T.combStarts.filter (B < ·)
      have hSgt_ne : Sgt.Nonempty := let ⟨x, hx, hBx⟩ := hnot; ⟨x, Finset.mem_filter.mpr ⟨hx, hBx⟩⟩
      let x₀ := Sgt.min' hSgt_ne
      have hx₀_mem : x₀ ∈ T.combStarts := (Finset.mem_filter.mp (Finset.min'_mem _ hSgt_ne)).1
      have hx₀_gt : B < x₀ := (Finset.mem_filter.mp (Finset.min'_mem _ hSgt_ne)).2
      let Sle := T.combStarts.filter (· ≤ B)
      have hSle_ne : Sle.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1_mem, by omega⟩⟩
      let m := (Sle.image (fun x ↦ x + C.length - 1)).max' (hSle_ne.image _)
      rcases Finset.mem_image.mp
          (Finset.max'_mem (Sle.image (fun x ↦ x + C.length - 1)) (hSle_ne.image _)) with
        ⟨xmax, hxmax_mem, hxmax_eq⟩
      have hxmax_cs : xmax ∈ T.combStarts := (Finset.mem_filter.mp hxmax_mem).1
      have hxmax_le : xmax ≤ B := (Finset.mem_filter.mp hxmax_mem).2
      have hm_ge_C : C.length ≤ m := by
        have h1_img := Finset.le_max' (Sle.image (fun x ↦ x + C.length - 1)) (1 + C.length - 1)
          (Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨h1_mem, by omega⟩, rfl⟩)
        change 1 + C.length - 1 ≤ m at h1_img; omega
      by_cases hm_lt : m < x₀
      · have hx₀_n : x₀ + C.length - 1 ≤ n := (T.combStarts_subset x₀ hx₀_mem).2
        have hcut : HasCut T m := hasCut_iff.mpr ⟨by omega, by omega, fun x hx ↦ by
          by_cases hxB : x ≤ B
          · exact Or.inl (Finset.le_max' (Sle.image (fun x ↦ x + C.length - 1))
              (x + C.length - 1)
              (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxB⟩, rfl⟩))
          · have hx_gt : x ∈ Sgt := Finset.mem_filter.mpr ⟨hx, not_le.mp hxB⟩
            have := Finset.min'_le _ x hx_gt; change x₀ ≤ x at this; exact Or.inr (by omega)⟩
        exact (isMetatile_iff.mp hT).2 m (by omega) (by omega) hcut
      · have hx₀_le_m : x₀ ≤ m := not_lt.mp hm_lt
        by_cases hx₀_C : x₀ ≤ C.length
        · have hsep := isSepFree_iff_forall_lt.mp T.combStarts_sepFree 1 h1_mem x₀ hx₀_mem
            (by omega)
          rw [mem_setOfComb] at hsep
          exact hsep ⟨by omega, mem_cells_of_mem_Ico_lastTooth (by omega) (by omega)⟩
        · have hsep := isSepFree_iff_forall_lt.mp T.combStarts_sepFree xmax hxmax_cs x₀ hx₀_mem
            (by omega)
          rw [mem_setOfComb] at hsep
          exact hsep ⟨by omega, mem_cells_of_mem_Ico_lastTooth (by omega) (by omega)⟩
    by_contra hgt; push Not at hgt
    set m := 2 * C.length - C.lastTooth - 1
    exact (isMetatile_iff.mp hT).2 m (by omega) (by omega)
      (hasCut_iff.mpr ⟨by omega, by omega,
        fun x hx ↦ Or.inl (by have := hbound_starts x hx; omega)⟩)

private lemma isMetatile_chainMetatile {C : Comb} (hg : C.gaps ≠ [])
    (m : ℕ) (hm : 1 ≤ m)
    {d n : ℕ} (hd : d = C.length - 1 - C.lastTooth) (hn : n = m * d + C.lastTooth + 1)
    (T : RestrictedOverlapTiling C n)
    (hT_cs : T.combStarts = (Finset.range m).image (fun k ↦ 1 + k * d)) :
    IsMetatile T := by
  have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  have hd_pos : 1 ≤ d := by omega
  have hlen_eq : C.length = d + C.lastTooth + 1 := by omega
  refine isMetatile_iff.mpr ⟨by omega, fun m' hm'1 hm'n hcut ↦ ?_⟩
  have hex : ∃ k < m, m' + 1 ≤ 1 + k * d := by
    have hx_last : 1 + (m - 1) * d ∈ T.combStarts := by
      rw [hT_cs]; exact Finset.mem_image.mpr ⟨m - 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hm_mul : (m - 1) * d + d = m * d := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
    rcases (hasCut_iff.mp hcut).2.2 (1 + (m - 1) * d) hx_last with hle | hge
    · omega
    · exact ⟨m - 1, by omega, hge⟩
  classical
  let k := Nat.find hex
  have hk_spec : k < m ∧ m' + 1 ≤ 1 + k * d := Nat.find_spec hex
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, zero_mul, add_zero] at hk_spec; omega
  obtain ⟨k', hk'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk_ne
  have hk'_not : ¬ m' + 1 ≤ 1 + k' * d := fun hle ↦
    Nat.find_min hex (show k' < Nat.find hex from by
      change k' < k; rw [hk'_eq]; exact Nat.lt_succ_self k') ⟨by omega, hle⟩
  have hx_mem : 1 + k' * d ∈ T.combStarts := by
    rw [hT_cs]; exact Finset.mem_image.mpr ⟨k', Finset.mem_range.mpr (by omega), rfl⟩
  rcases (hasCut_iff.mp hcut).2.2 (1 + k' * d) hx_mem with hle | hge
  · rw [hk'_eq, Nat.add_one_mul] at hk_spec; omega
  · exact hk'_not hge

/-- Explicit family of metatiles of length `m * (C.length - 1 - C.lastTooth) + C.lastTooth + 1`
(`1 ≤ m`) when `C` has at least one gap and `2 * C.lastTooth < C.length - 1`. -/
def chainMetatile {C : Comb} (hg : C.gaps ≠ []) (hlt : 2 * C.lastTooth < C.length - 1)
    (m : ℕ) (hm : 1 ≤ m) : Metatile C :=
  let d := C.length - 1 - C.lastTooth
  let n := m * d + C.lastTooth + 1
  let starts := (Finset.range m).image (fun k ↦ 1 + k * d)
  have h2 : C.lastTooth + 2 ≤ C.length := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  have hd_pos : 1 ≤ d := by omega
  have hrd : C.lastTooth < d := by omega
  have hlen_eq : C.length = d + C.lastTooth + 1 := by omega
  have hvalid : starts ∈ validCombStarts C n := by
    refine mem_validCombStarts.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk_mul : k * d ≤ (m - 1) * d := Nat.mul_le_mul_right d (by omega)
      have hm_mul : (m - 1) * d + d = m * d := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hm]
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hk_mul : (k + 1) * d ≤ m * d := Nat.mul_le_mul_right d hk
      rw [Nat.add_one_mul] at hk_mul; omega
    · rw [isSepFree_iff_forall_lt]
      intro x hx y hy hxy hmem
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hij : i < j := by
        by_contra hle; have := Nat.mul_le_mul_right d (not_lt.mp hle); omega
      have hdiff : 1 + j * d - (1 + i * d) = (j - i) * d := by
        rw [Nat.add_sub_add_left, ← Nat.sub_mul]
      rw [hdiff, mem_setOfComb] at hmem
      by_cases hji : j - i = 1
      · rw [hji, one_mul] at hmem
        exact length_sub_one_sub_lastTooth_notMem_cells hg hmem.2
      · have h2d : 2 * d ≤ (j - i) * d := Nat.mul_le_mul_right d (by omega)
        have hltC := C.lt_length_of_mem_cells hmem.2; omega
  let T := (restrictedOverlapTilingEquivValidCombStarts C n).symm ⟨starts, hvalid⟩
  have hT_cs : T.combStarts = starts :=
    restrictedOverlapTilingEquivValidCombStarts_symm_combStarts C n ⟨starts, hvalid⟩
  ⟨n, T, isMetatile_chainMetatile hg m hm rfl rfl T hT_cs⟩

@[simp] theorem chainMetatile_length {C : Comb} (hg : C.gaps ≠ [])
    (hlt : 2 * C.lastTooth < C.length - 1) (m : ℕ) (hm : 1 ≤ m) :
    (chainMetatile hg hlt m hm).1 = m * (C.length - 1 - C.lastTooth) + C.lastTooth + 1 := by
  rfl

@[simp] theorem chainMetatile_combStarts {C : Comb} (hg : C.gaps ≠ [])
    (hlt : 2 * C.lastTooth < C.length - 1) (m : ℕ) (hm : 1 ≤ m) :
    (chainMetatile hg hlt m hm).2.1.combStarts =
      (Finset.range m).image (fun k ↦ 1 + k * (C.length - 1 - C.lastTooth)) := by
  dsimp only [chainMetatile]
  rw [restrictedOverlapTilingEquivValidCombStarts_symm_combStarts]

@[simp] theorem chainMetatile_numCombs {C : Comb} (hg : C.gaps ≠ [])
    (hlt : 2 * C.lastTooth < C.length - 1) (m : ℕ) (hm : 1 ≤ m) :
    (chainMetatile hg hlt m hm).2.1.numCombs = m := by
  have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  rw [RestrictedOverlapTiling.numCombs_def, chainMetatile_combStarts,
    Finset.card_image_of_injective _ (fun k₁ k₂ hk ↦
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < C.length - 1 - C.lastTooth) (by omega)),
    Finset.card_range]

/-- Converse of Lemma 3.1 (`L:2r>=q`): when `C.gaps ≠ []` and `2 * C.lastTooth < C.length - 1`,
there are infinitely many metatiles of `C`. -/
theorem infinite_metatile_of_two_mul_lastTooth_lt {C : Comb} (hg : C.gaps ≠ [])
    (hlt : 2 * C.lastTooth < C.length - 1) : ¬ (Set.univ : Set (Metatile C)).Finite := by
  have h2 := lastTooth_add_two_le_length_of_gaps_ne_nil hg
  have hd_pos : 0 < C.length - 1 - C.lastTooth := by omega
  have hinj : Function.Injective (fun k : ℕ ↦ chainMetatile hg hlt (k + 1) (Nat.succ_pos k)) := by
    intro k₁ k₂ heq
    have hlen := congrArg Sigma.fst heq
    simp only [chainMetatile_length] at hlen
    have hmul : (k₁ + 1) * (C.length - 1 - C.lastTooth) =
        (k₂ + 1) * (C.length - 1 - C.lastTooth) := by omega
    have hsucc := Nat.eq_of_mul_eq_mul_right hd_pos hmul
    omega
  have : Infinite (Metatile C) := Infinite.of_injective _ hinj
  exact Set.infinite_univ

/-- Whenever `C.length - 1 ≤ 2 * C.lastTooth`, the type `Metatile C` is finite. -/
theorem nonempty_fintype_metatile_of_le_two_mul_lastTooth {C : Comb}
    (hle : C.length - 1 ≤ 2 * C.lastTooth) : Nonempty (Fintype (Metatile C)) := by
  set N := 2 * C.length - C.lastTooth
  have hbound : ∀ M : Metatile C, M.1 ≤ N := fun M ↦ by
    by_cases hg : C.gaps = []
    · rcases metatile_eq_of_gaps_nil hg M with rfl | rfl <;>
        simp only [N] <;> have := C.length_pos <;> have := lastTooth_le_length C <;> omega
    · exact length_le_of_isMetatile_of_le_two_mul_lastTooth hg hle M
  let f : Metatile C → Σ n : Fin (N + 1), RestrictedOverlapTiling C n :=
    fun M ↦ ⟨⟨M.1, Nat.lt_succ_of_le (hbound M)⟩, M.2.1⟩
  have hinj : Function.Injective f := by
    rintro ⟨n₁, T₁, h₁⟩ ⟨n₂, T₂, h₂⟩ heq
    have hn : n₁ = n₂ := congrArg (fun p ↦ p.1.1) heq
    subst hn
    have hT : T₁ = T₂ := eq_of_heq (Sigma.ext_iff.mp heq).2
    subst hT; rfl
  have hfin : Finite (Metatile C) := Finite.of_injective f hinj
  exact ⟨@Fintype.ofFinite _ hfin⟩

/-- Lemma 3.1 (`L:2r>=q`, gapped case): for a comb `C` with at least one gap, the set of metatiles
is finite if and only if `C.length - 1 ≤ 2 * C.lastTooth` ($2r \ge q$). -/
theorem finite_metatile_iff_le_two_mul_lastTooth {C : Comb} (hg : C.gaps ≠ []) :
    (Set.univ : Set (Metatile C)).Finite ↔ C.length - 1 ≤ 2 * C.lastTooth := by
  refine ⟨fun hfin ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hlt
    exact infinite_metatile_of_two_mul_lastTooth_lt hg (not_le.mp hlt) hfin
  · obtain ⟨hft⟩ := nonempty_fintype_metatile_of_le_two_mul_lastTooth hle
    exact Set.finite_univ

/-- Complete Lemma 3.1 (`L:2r>=q`): the set of metatiles of `C` is finite if and only if `C` is
gapless or satisfies `C.length - 1 ≤ 2 * C.lastTooth`. -/
theorem finite_metatile_iff (C : Comb) :
    (Set.univ : Set (Metatile C)).Finite ↔ C.gaps = [] ∨ C.length - 1 ≤ 2 * C.lastTooth := by
  by_cases hg : C.gaps = []
  · have hC : C = Comb.omino C.length C.length_pos := eq_omino_of_gaps_nil hg
    have hlt : C.lastTooth = C.length := by conv_lhs => rw [hC]; simp
    obtain ⟨hft⟩ := nonempty_fintype_metatile_of_le_two_mul_lastTooth (C := C) (by omega)
    exact ⟨fun _ ↦ Or.inl hg, fun _ ↦ Set.finite_univ⟩
  · exact (finite_metatile_iff_le_two_mul_lastTooth hg).trans
      ⟨Or.inr, fun h ↦ h.elim (fun h0 ↦ (hg h0).elim) id⟩

end FinitenessCharacterization

end Papers.arxiv_2210_08167
