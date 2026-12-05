module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Feller, Robert Hochberg,
   "T-Tetrominos in Arithmetic Progression", arXiv:2207.00533 (v2),
   https://arxiv.org/abs/2207.00533, DOI:
   https://doi.org/10.1016/j.disc.2024.113922. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00533.Defs

/-!
# Boundary Tilings, Rectangle Ramsey Bounds, and `L_{vdW}(3, 5) = 3`

Basic Ramsey-theoretic results for T-tetromino tilings along a boundary line and in rectangles,
together with the evaluation `L_{vdW}(3, 5) = 3` for two-dimensional grid arithmetic
progressions.

## Main declarations

- `Papers.arxiv_2207_00533.hasTileArithProg_two_of_isBoundaryTiling_seven`,
  `Papers.arxiv_2207_00533.exists_isBoundaryTiling_six_no_two_ap`: every boundary tiling
  covering `7` consecutive squares contains a `2`-term arithmetic progression, while `6` squares do
  not.
- `Papers.arxiv_2207_00533.vanDerWaerden_paper_spec`,
  `Papers.arxiv_2207_00533.hasTileArithProg_of_isBoundaryTiling_vanDerWaerden`,
  `Papers.arxiv_2207_00533.exists_boundary_hasTileArithProg`: boundary Ramsey theorem via
  `6`-colored van der Waerden numbers.
- `Papers.arxiv_2207_00533.tetrominoArrows_of_vanDerWaerden_six_le_width`,
  `Papers.arxiv_2207_00533.tetrominoArrows_of_vanDerWaerden_six_le_height`,
  `Papers.arxiv_2207_00533.exists_rect_hasTileArithProg`,
  `Papers.arxiv_2207_00533.exists_tetrominoRamsey_witness`,
  `Papers.arxiv_2207_00533.tetrominoRamsey_pos_dvd_arrows`: rectangle Ramsey corollary and
  well-definedness of `T_w(l)`.
- `Papers.arxiv_2207_00533.gridMonoArrows_three_five_three`,
  `Papers.arxiv_2207_00533.not_gridMonoArrows_three_five_four`,
  `Papers.arxiv_2207_00533.gridVanDerWaerdenMax_three_five`,
  `Papers.arxiv_2207_00533.gridVanDerWaerdenMax_three_ge_three`: proof of `L_{vdW}(3, 5) = 3`
  and its extension to width `w ≥ 5`.

## Source correspondence

Formalizes the basic boundary, rectangle, and 2D van der Waerden results from
`FinalVersion2.tex` (`arXiv:2207.00533v2`):
- Section 2: Theorem 1, Theorem 2, Theorem 3, and Corollary 4.
- Sections 4–5 (Figure 8 and Section 5.1): `L_{vdW}(3, 5) = 3`.
-/

public section

namespace Papers.arxiv_2207_00533

open Combinatorics.Grid Finset

/-! ### 1. Boundary Tile Characterization -/

section BoundaryHelpers

private lemma boundary_cell_char {t : Tetromino} (ht : ∀ p ∈ t.cells, 0 ≤ p.2) {x : ℤ}
    (hx : (x, 0) ∈ t.cells) :
    t.anchor.2 = 0 ∧
      match t.dir with
      | .d => x = t.anchor.1 ∨ x = t.anchor.1 + 1 ∨ x = t.anchor.1 + 2
      | .u => x = t.anchor.1 + 1
      | .r => x = t.anchor.1
      | .l => x = t.anchor.1 + 1 := by
  rcases t with ⟨dir, ⟨ax, ay⟩⟩
  cases dir
  · rw [Tetromino.mem_cells_d] at hx
    have ha2 : 0 ≤ ay := ht (ax, ay) (Tetromino.mem_cells_d.mpr (Or.inl rfl))
    rcases hx with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> dsimp only <;> omega
  · rw [Tetromino.mem_cells_u] at hx
    have ha2 : 0 ≤ ay := ht (ax + 1, ay) (Tetromino.mem_cells_u.mpr (Or.inl rfl))
    rcases hx with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> dsimp only <;> omega
  · rw [Tetromino.mem_cells_r] at hx
    have ha2 : 0 ≤ ay := ht (ax, ay) (Tetromino.mem_cells_r.mpr (Or.inl rfl))
    rcases hx with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> dsimp only <;> omega
  · rw [Tetromino.mem_cells_l] at hx
    have ha2 : 0 ≤ ay := ht (ax + 1, ay) (Tetromino.mem_cells_l.mpr (Or.inl rfl))
    rcases hx with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> dsimp only <;> omega

private lemma exists_boundaryTile {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling B P) (i : Fin B) :
    ∃ t : Tetromino, t.cells ∈ P.parts ∧ ((i : ℤ), 0) ∈ t.cells := by
  obtain ⟨part, hpart, hi⟩ := P.exists_mem (hP.mem_boundary i)
  obtain ⟨t, rfl⟩ := hP.isTetrominoTiling part hpart
  exact ⟨t, hpart, hi⟩

private noncomputable def boundaryTile {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling B P) (i : Fin B) : Tetromino :=
  Classical.choose (exists_boundaryTile hP i)

private lemma boundaryTile_mem_parts {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling B P) (i : Fin B) : (boundaryTile hP i).cells ∈ P.parts :=
  (Classical.choose_spec (exists_boundaryTile hP i)).1

private lemma mem_boundaryTile {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling B P) (i : Fin B) : ((i : ℤ), 0) ∈ (boundaryTile hP i).cells :=
  (Classical.choose_spec (exists_boundaryTile hP i)).2

private lemma boundaryTile_nonneg_snd {B : ℕ} {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling B P) (i : Fin B) :
    ∀ p ∈ (boundaryTile hP i).cells, 0 ≤ p.2 :=
  fun _ hp ↦ hP.nonneg_snd (P.subset (boundaryTile_mem_parts hP i) hp)

end BoundaryHelpers

/-! ### 2. Seven-Square Boundary Theorem and Sharpness -/

section BoundarySeven

private lemma eq_of_same_dir_of_not_hasTileArithProg_two {S : Finset (ℤ × ℤ)}
    {P : Finpartition S} (hno : ¬ HasTileArithProg P 2) {t₁ t₂ : Tetromino}
    (ht₁ : t₁.cells ∈ P.parts) (ht₂ : t₂.cells ∈ P.parts) (hdir : t₁.dir = t₂.dir) :
    t₁ = t₂ := by
  by_contra hne
  have hanc : t₁.anchor ≠ t₂.anchor := by
    intro ha
    exact hne (by cases t₁; cases t₂; simp only [Tetromino.mk.injEq] at *; exact ⟨hdir, ha⟩)
  let v : ℤ × ℤ := (t₂.anchor.1 - t₁.anchor.1, t₂.anchor.2 - t₁.anchor.2)
  have hv : v ≠ (0, 0) := by
    intro hv0
    exact hanc (Prod.ext (by have := congrArg Prod.fst hv0; dsimp [v] at this; omega)
      (by have := congrArg Prod.snd hv0; dsimp [v] at this; omega))
  apply hno
  refine hasTileArithProg_iff.mpr ⟨t₁, v, isTileArithProg_iff.mpr ⟨hv, fun i hi ↦ ?_⟩⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [Nat.cast_zero, zero_mul]
    have ht0 : t₁.translate (0, 0) = t₁ := by ext <;> simp
    rw [ht0]
    exact ht₁
  · simp only [Nat.cast_one, one_mul]
    have ht1 : t₁.translate (v.1, v.2) = t₂ := by
      rw [Tetromino.translate_def]
      cases t₁; cases t₂
      simp only at hdir ⊢
      ext <;> dsimp [v] <;> simp [hdir]
    rw [ht1]
    exact ht₂

/-- Any boundary tiling covering `7` consecutive boundary squares contains a `2`-term arithmetic
progression of T-tetrominos. -/
theorem hasTileArithProg_two_of_isBoundaryTiling_seven {S : Finset (ℤ × ℤ)}
    {P : Finpartition S} (hP : IsBoundaryTiling 7 P) : HasTileArithProg P 2 := by
  by_contra hno
  let f : Fin 7 → TetrominoDir := fun i ↦ (boundaryTile hP i).dir
  have hfiber_le_one : ∀ dir ∈ ({.u, .r, .l} : Finset TetrominoDir),
      #((Finset.univ : Finset (Fin 7)).filter (fun i ↦ f i = dir)) ≤ 1 := by
    intro dir hdir
    refine Finset.card_le_one.mpr fun i₁ hi₁ i₂ hi₂ ↦ ?_
    rw [Finset.mem_filter] at hi₁ hi₂
    have hdir₁ : (boundaryTile hP i₁).dir = dir := hi₁.2
    have hdir₂ : (boundaryTile hP i₂).dir = dir := hi₂.2
    have htile : boundaryTile hP i₁ = boundaryTile hP i₂ :=
      eq_of_same_dir_of_not_hasTileArithProg_two hno (boundaryTile_mem_parts hP i₁)
        (boundaryTile_mem_parts hP i₂) (hdir₁.trans hdir₂.symm)
    have hc₁ := (boundary_cell_char (boundaryTile_nonneg_snd hP i₁) (mem_boundaryTile hP i₁)).2
    have hc₂ := (boundary_cell_char (boundaryTile_nonneg_snd hP i₂) (mem_boundaryTile hP i₂)).2
    rw [← htile] at hc₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hdir
    rw [hdir₁] at hc₁ hc₂
    rcases hdir with rfl | rfl | rfl <;> exact Fin.ext (by omega)
  have hfiber_d : #((Finset.univ : Finset (Fin 7)).filter (fun i ↦ f i = .d)) ≤ 3 := by
    set F := (Finset.univ : Finset (Fin 7)).filter (fun i ↦ f i = .d)
    by_cases hne : F.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀' : f i₀ = .d := (Finset.mem_filter.mp hi₀).2
      let a : ℤ := (boundaryTile hP i₀).anchor.1
      have hsub : F.image (fun i : Fin 7 ↦ (i : ℤ)) ⊆ {a, a + 1, a + 2} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        have hi' : (boundaryTile hP i).dir = .d := (Finset.mem_filter.mp hi).2
        have htile : boundaryTile hP i = boundaryTile hP i₀ :=
          eq_of_same_dir_of_not_hasTileArithProg_two hno (boundaryTile_mem_parts hP i)
            (boundaryTile_mem_parts hP i₀) (hi'.trans hi₀'.symm)
        have hc := (boundary_cell_char (boundaryTile_nonneg_snd hP i) (mem_boundaryTile hP i)).2
        rw [hi'] at hc
        rw [htile] at hc
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hc
      have hinj : Function.Injective (fun i : Fin 7 ↦ (i : ℤ)) :=
        fun i₁ i₂ h ↦ Fin.ext (Int.ofNat.inj h)
      have hcard3 : #({a, a + 1, a + 2} : Finset ℤ) ≤ 3 := by
        have h1 := Finset.card_insert_le a ({a + 1, a + 2} : Finset ℤ)
        have h2 := Finset.card_insert_le (a + 1) ({a + 2} : Finset ℤ)
        simp only [Finset.card_singleton] at h2
        omega
      calc
        #F = #(F.image (fun i : Fin 7 ↦ (i : ℤ))) := (Finset.card_image_of_injective F hinj).symm
        _ ≤ #({a, a + 1, a + 2} : Finset ℤ) := Finset.card_le_card hsub
        _ ≤ 3 := hcard3
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      decide
  have hsum : #(Finset.univ : Finset (Fin 7)) =
      ∑ dir : TetrominoDir, #((Finset.univ : Finset (Fin 7)).filter (fun i ↦ f i = dir)) :=
    Finset.card_eq_sum_card_fiberwise (fun i _ ↦ Finset.mem_univ (f i))
  have huniv : (Finset.univ : Finset TetrominoDir) = {.d, .u, .r, .l} := by
    ext dir
    cases dir <;> simp
  rw [Finset.card_fin, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
  have hu := hfiber_le_one .u (by decide)
  have hr := hfiber_le_one .r (by decide)
  have hl := hfiber_le_one .l (by decide)
  omega

/-- Sharpness witness: there exists a boundary tiling of `6` consecutive squares along `y = 0`
with no `2`-term arithmetic progression of T-tetrominos. -/
theorem exists_isBoundaryTiling_six_no_two_ap :
    ∃ (S : Finset (ℤ × ℤ)) (P : Finpartition S),
      IsBoundaryTiling 6 P ∧ ¬ HasTileArithProg P 2 := by
  let tU : Tetromino := ⟨.u, (-1, 0)⟩
  let tD : Tetromino := ⟨.d, (1, 0)⟩
  let tL : Tetromino := ⟨.l, (3, 0)⟩
  let tR : Tetromino := ⟨.r, (5, 0)⟩
  let S : Finset (ℤ × ℤ) := tU.cells ∪ tD.cells ∪ tL.cells ∪ tR.cells
  let P : Finpartition S := {
    parts := {tU.cells, tD.cells, tL.cells, tR.cells}
    supIndep := by decide
    sup_parts := by decide
    bot_notMem := by decide
  }
  have hP_tet : P.IsTetrominoTiling := by
    refine Finpartition.isTetrominoTiling_iff.mpr fun part hpart ↦ ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hpart
    rcases hpart with rfl | rfl | rfl | rfl
    · exact ⟨tU, rfl⟩
    · exact ⟨tD, rfl⟩
    · exact ⟨tL, rfl⟩
    · exact ⟨tR, rfl⟩
  have hB : IsBoundaryTiling 6 P := by
    refine isBoundaryTiling_iff.mpr ⟨hP_tet, ?_, ?_⟩
    · decide
    · decide
  refine ⟨S, P, hB, fun hap ↦ ?_⟩
  rcases hasTileArithProg_iff.mp hap with ⟨t₀, v, hv⟩
  have hvne : v ≠ (0, 0) := hv.ne_zero
  have ht0 : t₀.cells ∈ P.parts := by
    have h0 := hv.mem_parts (i := 0) (by omega)
    simp only [Nat.cast_zero, zero_mul] at h0
    have hz : t₀.translate (0, 0) = t₀ := by ext <;> simp
    rw [hz] at h0
    exact h0
  have ht1 : (t₀.translate v).cells ∈ P.parts := by
    have h1 := hv.mem_parts (i := 1) (by omega)
    simpa using h1
  have mem_four : ∀ t : Tetromino, t.cells ∈ P.parts → t = tU ∨ t = tD ∨ t = tL ∨ t = tR := by
    intro t ht
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with h | h | h | h
    · exact Or.inl (Tetromino.cells_injective h)
    · exact Or.inr (Or.inl (Tetromino.cells_injective h))
    · exact Or.inr (Or.inr (Or.inl (Tetromino.cells_injective h)))
    · exact Or.inr (Or.inr (Or.inr (Tetromino.cells_injective h)))
  have hdir : (t₀.translate v).dir = t₀.dir := Tetromino.translate_dir v t₀
  have hanc : (t₀.translate v).anchor ≠ t₀.anchor := by
    intro hEq
    rw [Tetromino.translate_anchor] at hEq
    exact hvne (Prod.ext (by have := congrArg Prod.fst hEq; omega)
      (by have := congrArg Prod.snd hEq; omega))
  have ht0' := mem_four t₀ ht0
  have ht1' := mem_four (t₀.translate v) ht1
  rcases ht0' with h0 | h0 | h0 | h0 <;> rcases ht1' with h1 | h1 | h1 | h1 <;>
    first
    | exact hanc (congrArg Tetromino.anchor (h1.trans h0.symm))
    | (have hd := congrArg Tetromino.dir h1; rw [hdir, h0] at hd; cases hd)

end BoundarySeven

/-! ### 3. General Boundary Ramsey Theorem via van der Waerden's Theorem -/

section BoundaryVanDerWaerden

/-- Restatement of van der Waerden's theorem on `{1, ..., W(r, l)}` for `r ≥ 1` colors and
progression length `l ≥ 1`. -/
theorem vanDerWaerden_paper_spec {r l : ℕ} (hr : 1 ≤ r) (hl : 1 ≤ l) :
    1 ≤ Nat.vanDerWaerden r l ∧ l ≤ Nat.vanDerWaerden r l ∧
      ∀ c : {x : ℕ // 1 ≤ x ∧ x ≤ Nat.vanDerWaerden r l} → Fin r,
        ∃ (col : Fin r) (a d : ℕ), 1 ≤ a ∧ 0 < d ∧
          ∀ u : ℕ, u < l →
            ∃ h : 1 ≤ a + u * d ∧ a + u * d ≤ Nat.vanDerWaerden r l,
              c ⟨a + u * d, h⟩ = col :=
  ⟨hl.trans (Nat.le_vanDerWaerden hr l), Nat.le_vanDerWaerden hr l,
    Nat.isArithProgRamsey_iff_iccOne.mp (Nat.isArithProgRamsey_vanDerWaerden r l)⟩

private def boundaryColor (x : ℤ) (t : Tetromino) : Fin 6 :=
  match t.dir with
  | .u => 0
  | .l => 1
  | .r => 2
  | .d =>
    if x = t.anchor.1 then 3
    else if x = t.anchor.1 + 1 then 4
    else 5

private lemma eq_translate_of_boundaryColor_eq {t₁ t₂ : Tetromino}
    (ht₁ : ∀ p ∈ t₁.cells, 0 ≤ p.2) (ht₂ : ∀ p ∈ t₂.cells, 0 ≤ p.2)
    {x₁ x₂ : ℤ} (hx₁ : (x₁, 0) ∈ t₁.cells) (hx₂ : (x₂, 0) ∈ t₂.cells)
    (hcol : boundaryColor x₁ t₁ = boundaryColor x₂ t₂) :
    t₂ = t₁.translate (x₂ - x₁, 0) := by
  have hc₁ := boundary_cell_char ht₁ hx₁
  have hc₂ := boundary_cell_char ht₂ hx₂
  rcases t₁ with ⟨d₁, a₁⟩
  rcases t₂ with ⟨d₂, a₂⟩
  cases d₁ <;> cases d₂ <;> simp only [boundaryColor] at hcol <;> simp only [] at hc₁ hc₂
  · rcases hc₁ with ⟨ha₁, hx₁'⟩
    rcases hc₂ with ⟨ha₂, hx₂'⟩
    split_ifs at hcol <;> simp only [Fin.ext_iff] at hcol <;>
      first
      | exact absurd hcol (by omega)
      | (rw [Tetromino.translate_def]; ext <;> simp <;> omega)
  all_goals
    first
    | (split_ifs at hcol <;> simp only [Fin.ext_iff] at hcol <;> exact absurd hcol (by omega))
    | (simp only [Fin.ext_iff] at hcol; exact absurd hcol (by omega))
    | (rw [Tetromino.translate_def]; ext <;> simp <;> omega)

/-- Any boundary tiling covering `W(6, l)` consecutive squares contains an `l`-term arithmetic
progression of T-tetrominos for `l ≥ 1`. -/
theorem hasTileArithProg_of_isBoundaryTiling_vanDerWaerden {l : ℕ} (hl : 1 ≤ l)
    {S : Finset (ℤ × ℤ)} {P : Finpartition S}
    (hP : IsBoundaryTiling (Nat.vanDerWaerden 6 l) P) :
    HasTileArithProg P l := by
  let B : ℕ := Nat.vanDerWaerden 6 l
  let c : Fin B → Fin 6 := fun i ↦ boundaryColor i (boundaryTile hP i)
  have hvdw := Nat.isArithProgRamsey_iff.mp (Nat.isArithProgRamsey_vanDerWaerden 6 l) c
  rcases Nat.hasMonoArithProg_iff.mp hvdw with ⟨col, a, d, hd, hap⟩
  obtain ⟨haB, hca⟩ := hap 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at haB hca
  let t₀ : Tetromino := boundaryTile hP ⟨a, haB⟩
  let v : ℤ × ℤ := ((d : ℤ), 0)
  have hv : v ≠ (0, 0) := by
    intro hv0
    have := congrArg Prod.fst hv0
    dsimp [v] at this
    omega
  refine hasTileArithProg_iff.mpr ⟨t₀, v, isTileArithProg_iff.mpr ⟨hv, fun u hu ↦ ?_⟩⟩
  obtain ⟨hmem_u, hcol_u⟩ := hap u hu
  have hceq : boundaryColor ((a + u * d : ℕ) : ℤ) (boundaryTile hP ⟨a + u * d, hmem_u⟩) =
      boundaryColor (a : ℤ) t₀ := hcol_u.trans hca.symm
  have htr : boundaryTile hP ⟨a + u * d, hmem_u⟩ =
      t₀.translate (((a + u * d : ℕ) : ℤ) - (a : ℤ), 0) :=
    eq_translate_of_boundaryColor_eq (boundaryTile_nonneg_snd hP ⟨a, haB⟩)
      (boundaryTile_nonneg_snd hP ⟨a + u * d, hmem_u⟩)
      (mem_boundaryTile hP ⟨a, haB⟩) (mem_boundaryTile hP ⟨a + u * d, hmem_u⟩) hceq.symm
  have hstep : (((a + u * d : ℕ) : ℤ) - (a : ℤ), (0 : ℤ)) = ((u : ℤ) * v.1, (u : ℤ) * v.2) :=
    Prod.ext (by dsimp [v]; exact add_sub_cancel_left _ _) (by simp [v])
  rw [← hstep, ← htr]
  exact boundaryTile_mem_parts hP ⟨a + u * d, hmem_u⟩

/-- Existence of a universal boundary length `B ≥ 1` forcing an `l`-term T-tetromino arithmetic
progression in every boundary tiling of length `B`. -/
theorem exists_boundary_hasTileArithProg {l : ℕ} (hl : 1 ≤ l) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {S : Finset (ℤ × ℤ)} (P : Finpartition S),
      IsBoundaryTiling B P → HasTileArithProg P l :=
  ⟨Nat.vanDerWaerden 6 l, hl.trans (Nat.le_vanDerWaerden (by decide) l),
    fun _ hP ↦ hasTileArithProg_of_isBoundaryTiling_vanDerWaerden hl hP⟩

end BoundaryVanDerWaerden

/-! ### 4. Rectangle Ramsey Corollary and Existence of `T_w(l)` -/

section RectangleRamsey

/-- Any `h × w` rectangle with `0 < h` and `W(6, l) ≤ w` forces an `l`-term T-tetromino
arithmetic progression (`(h, w) → l`). -/
theorem tetrominoArrows_of_vanDerWaerden_six_le_width {h w l : ℕ} (hl : 1 ≤ l)
    (hh : 0 < h) (hw : Nat.vanDerWaerden 6 l ≤ w) : TetrominoArrows h w l := by
  refine tetrominoArrows_iff.mpr fun P hP ↦ ?_
  exact hasTileArithProg_of_isBoundaryTiling_vanDerWaerden hl
    (IsTetrominoTiling.isBoundaryTiling hw hh hP)

/-- Any `h × w` rectangle with `0 < w` and `W(6, l) ≤ h` forces an `l`-term T-tetromino
arithmetic progression (`(h, w) → l`). -/
theorem tetrominoArrows_of_vanDerWaerden_six_le_height {h w l : ℕ} (hl : 1 ≤ l)
    (hw : 0 < w) (hh : Nat.vanDerWaerden 6 l ≤ h) : TetrominoArrows h w l :=
  tetrominoArrows_swap_iff.mpr (tetrominoArrows_of_vanDerWaerden_six_le_width hl hw hh)

/-- Rectangle Ramsey theorem: for every `l ≥ 1`, there exists `B ≥ 1` such that every tiling of a
nonempty `h × w` rectangle with `B ≤ h` or `B ≤ w` contains an `l`-term T-tetromino arithmetic
progression. -/
theorem exists_rect_hasTileArithProg {l : ℕ} (hl : 1 ≤ l) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {h w : ℕ}, 0 < h → 0 < w → B ≤ h ∨ B ≤ w → TetrominoArrows h w l := by
  refine ⟨Nat.vanDerWaerden 6 l, hl.trans (Nat.le_vanDerWaerden (by decide) l),
    fun {h w} hh hw hside ↦ ?_⟩
  rcases hside with hhB | hwB
  · exact tetrominoArrows_of_vanDerWaerden_six_le_height hl hw hhB
  · exact tetrominoArrows_of_vanDerWaerden_six_le_width hl hh hwB

/-- Explicit existence witness `4 * W(6, l)` for the tile Ramsey number `T_w(l)` when `0 < w`
and `1 ≤ l`. -/
theorem exists_tetrominoRamsey_witness {w l : ℕ} (hw : 0 < w) (hl : 1 ≤ l) :
    ∃ T : ℕ, 0 < T ∧ 4 ∣ T ∧ TetrominoArrows w T l := by
  have hW : 1 ≤ Nat.vanDerWaerden 6 l := hl.trans (Nat.le_vanDerWaerden (by decide) l)
  refine ⟨4 * Nat.vanDerWaerden 6 l, by omega, dvd_mul_right 4 _, ?_⟩
  exact tetrominoArrows_of_vanDerWaerden_six_le_width hl hw (by omega)

/-- For every `0 < w` and `1 ≤ l`, `T_w(l)` is a positive multiple of `4` satisfying
`(w, T_w(l)) → l`. -/
theorem tetrominoRamsey_pos_dvd_arrows {w l : ℕ} (hw : 0 < w) (hl : 1 ≤ l) :
    0 < tetrominoRamsey w l ∧ 4 ∣ tetrominoRamsey w l ∧
      TetrominoArrows w (tetrominoRamsey w l) l :=
  tetrominoRamsey_spec (exists_tetrominoRamsey_witness hw hl)

end RectangleRamsey

/-! ### 5. Two-Dimensional van der Waerden Number `L_{vdW}(3, 5) = 3` -/

section GridThreeFive

private lemma hasGridMonoAP_three_five_neg_color {c : Fin 3 × Fin 5 → Fin 2}
    (h : HasGridMonoAP 3 5 3 (fun p ↦ 1 - c p)) : HasGridMonoAP 3 5 3 c := by
  rcases hasGridMonoAP_iff.mp h with ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  refine hasGridMonoAP_iff.mpr ⟨1 - col, x₀, y₀, dx, dy, hne, fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hc⟩ := hmem i hi
  refine ⟨hx, hy, ?_⟩
  exact Fin.ext (by have := congrArg Fin.val hc; omega)

private lemma hasGridMonoAP_three_five_flipX {c : Fin 3 × Fin 5 → Fin 2}
    (h : HasGridMonoAP 3 5 3 (fun p ↦ c (Fin.rev p.1, p.2))) : HasGridMonoAP 3 5 3 c := by
  rcases hasGridMonoAP_iff.mp h with ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  have hne' : (-dx, dy) ≠ (0, 0) := fun h0 ↦ by
    rcases Prod.mk.inj h0 with ⟨h1, h2⟩
    exact hne (Prod.ext (by omega) h2)
  refine hasGridMonoAP_iff.mpr ⟨col, 2 - x₀, y₀, -dx, dy, hne', fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hc⟩ := hmem i hi
  have hmul : (i : ℤ) * -dx = -((i : ℤ) * dx) := mul_neg _ _
  refine ⟨⟨by omega, by omega⟩, hy, ?_⟩
  have hrev : (⟨(2 - x₀ + (i : ℤ) * -dx).toNat, by omega⟩ : Fin 3) =
      Fin.rev ⟨(x₀ + (i : ℤ) * dx).toNat, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  dsimp at hc
  rwa [hrev]

private lemma hasGridMonoAP_three_five_flipY {c : Fin 3 × Fin 5 → Fin 2}
    (h : HasGridMonoAP 3 5 3 (fun p ↦ c (p.1, Fin.rev p.2))) : HasGridMonoAP 3 5 3 c := by
  rcases hasGridMonoAP_iff.mp h with ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  have hne' : (dx, -dy) ≠ (0, 0) := fun h0 ↦ by
    rcases Prod.mk.inj h0 with ⟨h1, h2⟩
    exact hne (Prod.ext h1 (by omega))
  refine hasGridMonoAP_iff.mpr ⟨col, x₀, 4 - y₀, dx, -dy, hne', fun i hi ↦ ?_⟩
  obtain ⟨hx, hy, hc⟩ := hmem i hi
  have hmul : (i : ℤ) * -dy = -((i : ℤ) * dy) := mul_neg _ _
  refine ⟨hx, ⟨by omega, by omega⟩, ?_⟩
  have hrev : (⟨(4 - y₀ + (i : ℤ) * -dy).toNat, by omega⟩ : Fin 5) =
      Fin.rev ⟨(y₀ + (i : ℤ) * dy).toNat, by omega⟩ :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  dsimp at hc
  rwa [hrev]

private lemma hasGridMonoAP_three_of_pts {c : Fin 3 × Fin 5 → Fin 2} (col : Fin 2)
    (p₀ p₁ p₂ : Fin 3 × Fin 5) (hne : p₀ ≠ p₁)
    (hx : (p₁.1.1 : ℤ) - p₀.1.1 = p₂.1.1 - p₁.1.1)
    (hy : (p₁.2.1 : ℤ) - p₀.2.1 = p₂.2.1 - p₁.2.1)
    (h₀ : c p₀ = col) (h₁ : c p₁ = col) (h₂ : c p₂ = col) :
    HasGridMonoAP 3 5 3 c := by
  let x₀ : ℤ := p₀.1.1
  let y₀ : ℤ := p₀.2.1
  let dx : ℤ := (p₁.1.1 : ℤ) - p₀.1.1
  let dy : ℤ := (p₁.2.1 : ℤ) - p₀.2.1
  have hvne : (dx, dy) ≠ (0, 0) := by
    intro h0
    apply hne
    ext <;> [have := congrArg Prod.fst h0; have := congrArg Prod.snd h0] <;>
      dsimp [dx, dy] at this <;> omega
  refine hasGridMonoAP_iff.mpr ⟨col, x₀, y₀, dx, dy, hvne, fun i hi ↦ ?_⟩
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    convert h₀ using 2
    ext <;> simp [x₀, y₀]
  · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    convert h₁ using 2
    ext <;> dsimp [x₀, y₀, dx, dy] <;> omega
  · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
    convert h₂ using 2
    ext <;> dsimp [x₀, y₀, dx, dy] <;> omega

private lemma eq_other_mid_of_no_ap {c : Fin 3 × Fin 5 → Fin 2}
    (hno : ¬ HasGridMonoAP 3 5 3 c) {col : Fin 2} (p₀ p₁ p₂ : Fin 3 × Fin 5)
    (hne : p₀ ≠ p₁) (hx : (p₁.1.1 : ℤ) - p₀.1.1 = p₂.1.1 - p₁.1.1)
    (hy : (p₁.2.1 : ℤ) - p₀.2.1 = p₂.2.1 - p₁.2.1)
    (h₀ : c p₀ = col) (h₂ : c p₂ = col) : c p₁ = 1 - col := by
  by_contra h1
  exact hno (hasGridMonoAP_three_of_pts col p₀ p₁ p₂ hne hx hy h₀
    (Fin.ext (by omega)) h₂)

private lemma eq_other_end_of_no_ap {c : Fin 3 × Fin 5 → Fin 2}
    (hno : ¬ HasGridMonoAP 3 5 3 c) {col : Fin 2} (p₀ p₁ p₂ : Fin 3 × Fin 5)
    (hne : p₀ ≠ p₁) (hx : (p₁.1.1 : ℤ) - p₀.1.1 = p₂.1.1 - p₁.1.1)
    (hy : (p₁.2.1 : ℤ) - p₀.2.1 = p₂.2.1 - p₁.2.1)
    (h₀ : c p₀ = col) (h₁ : c p₁ = col) : c p₂ = 1 - col := by
  by_contra h2
  exact hno (hasGridMonoAP_three_of_pts col p₀ p₁ p₂ hne hx hy h₀ h₁
    (Fin.ext (by omega)))

private lemma hasGridMonoAP_three_five_caseAE {c : Fin 3 × Fin 5 → Fin 2}
    (hH : c (1, 2) = 0) (hA : c (0, 0) = 1) (hE : c (0, 4) = 1) :
    HasGridMonoAP 3 5 3 c := by
  by_contra hno
  have hC : c (0, 2) = 0 :=
    eq_other_mid_of_no_ap hno (0, 0) (0, 2) (0, 4) (by decide) (by decide) (by decide) hA hE
  have hM : c (2, 2) = 1 :=
    eq_other_end_of_no_ap hno (0, 2) (1, 2) (2, 2) (by decide) (by decide) (by decide) hC hH
  have hG : c (1, 1) = 0 :=
    eq_other_mid_of_no_ap hno (0, 0) (1, 1) (2, 2) (by decide) (by decide) (by decide) hA hM
  have hI : c (1, 3) = 0 :=
    eq_other_mid_of_no_ap hno (0, 4) (1, 3) (2, 2) (by decide) (by decide) (by decide) hE hM
  exact hno (hasGridMonoAP_three_of_pts 0 (1, 1) (1, 2) (1, 3) (by decide) (by decide) (by decide)
    hG hH hI)

private lemma hasGridMonoAP_three_five_caseAK {c : Fin 3 × Fin 5 → Fin 2}
    (hH : c (1, 2) = 0) (hA : c (0, 0) = 1) (hK : c (2, 0) = 1) :
    HasGridMonoAP 3 5 3 c := by
  by_contra hno
  have hF : c (1, 0) = 0 :=
    eq_other_mid_of_no_ap hno (0, 0) (1, 0) (2, 0) (by decide) (by decide) (by decide) hA hK
  have hG : c (1, 1) = 1 :=
    eq_other_mid_of_no_ap hno (1, 0) (1, 1) (1, 2) (by decide) (by decide) (by decide) hF hH
  have hM : c (2, 2) = 0 :=
    eq_other_end_of_no_ap hno (0, 0) (1, 1) (2, 2) (by decide) (by decide) (by decide) hA hG
  have hC : c (0, 2) = 1 :=
    eq_other_end_of_no_ap hno (2, 2) (1, 2) (0, 2) (by decide) (by decide) (by decide) hM hH
  exact hno (hasGridMonoAP_three_of_pts 1 (0, 2) (1, 1) (2, 0) (by decide) (by decide) (by decide)
    hC hG hK)

private lemma hasGridMonoAP_three_five_of_center {c : Fin 3 × Fin 5 → Fin 2}
    (hH : c (1, 2) = 0) : HasGridMonoAP 3 5 3 c := by
  by_contra hno
  have hAP : c (0, 0) = 1 ∨ c (2, 4) = 1 := by
    by_contra h0
    have hA : c (0, 0) = 0 := Fin.ext (by omega)
    have hP : c (2, 4) = 0 := Fin.ext (by omega)
    exact hno (hasGridMonoAP_three_of_pts 0 (0, 0) (1, 2) (2, 4)
      (by decide) (by decide) (by decide) hA hH hP)
  have hEK : c (0, 4) = 1 ∨ c (2, 0) = 1 := by
    by_contra h0
    have hE : c (0, 4) = 0 := Fin.ext (by omega)
    have hK : c (2, 0) = 0 := Fin.ext (by omega)
    exact hno (hasGridMonoAP_three_of_pts 0 (0, 4) (1, 2) (2, 0)
      (by decide) (by decide) (by decide) hE hH hK)
  rcases hAP with hA | hP <;> rcases hEK with hE | hK
  · exact hno (hasGridMonoAP_three_five_caseAE hH hA hE)
  · exact hno (hasGridMonoAP_three_five_caseAK hH hA hK)
  · exact hno (hasGridMonoAP_three_five_flipY
      (hasGridMonoAP_three_five_caseAK (by simpa using hH)
        (by simpa using hE) (by simpa using hP)))
  · exact hno (hasGridMonoAP_three_five_flipX
      (hasGridMonoAP_three_five_caseAE (by simpa using hH)
        (by simpa using hK) (by simpa using hP)))

/-- Every `2`-coloring of a `3 × 5` grid contains a monochromatic `3`-term arithmetic
progression. -/
theorem gridMonoArrows_three_five_three : GridMonoArrows 3 5 3 := by
  refine gridMonoArrows_iff.mpr fun c ↦ ?_
  by_cases hH : c (1, 2) = 0
  · exact hasGridMonoAP_three_five_of_center hH
  · refine hasGridMonoAP_three_five_neg_color (hasGridMonoAP_three_five_of_center ?_)
    exact Fin.ext (by dsimp; omega)

/-- The alternating vertical-stripe `2`-coloring of a `3 × 5` grid avoids monochromatic `4`-term
arithmetic progressions. -/
theorem not_gridMonoArrows_three_five_four : ¬ GridMonoArrows 3 5 4 := by
  let c : Fin 3 × Fin 5 → Fin 2 := fun p ↦ ⟨p.2.1 % 2, Nat.mod_lt _ (by omega)⟩
  intro harr
  rcases hasGridMonoAP_iff.mp (gridMonoArrows_iff.mp harr c) with
    ⟨col, x₀, y₀, dx, dy, hne, hmem⟩
  obtain ⟨hx0, hy0, hc0⟩ := hmem 0 (by omega)
  obtain ⟨hx1, hy1, hc1⟩ := hmem 1 (by omega)
  obtain ⟨hx3, hy3, _⟩ := hmem 3 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hx0 hy0 hc0
  simp only [Nat.cast_one, one_mul] at hx1 hy1 hc1
  by_cases hdy : dy = 0
  · have hdx : dx ≠ 0 := fun hdx0 ↦ hne (Prod.ext hdx0 hdy)
    omega
  · by_cases heven : dy % 2 = 0
    · omega
    · have h0' : (y₀.toNat : ℤ) % 2 = col.1 := by
        have hv := congrArg Fin.val hc0
        dsimp [c] at hv
        exact_mod_cast hv
      have h1' : ((y₀ + dy).toNat : ℤ) % 2 = col.1 := by
        have hv := congrArg Fin.val hc1
        dsimp [c] at hv
        exact_mod_cast hv
      rw [Int.toNat_of_nonneg hy0.1] at h0'
      rw [Int.toNat_of_nonneg hy1.1] at h1'
      omega

/-- Exact value of the 2D grid van der Waerden threshold: `L_{vdW}(3, 5) = 3`. -/
theorem gridVanDerWaerdenMax_three_five : gridVanDerWaerdenMax 3 5 = 3 :=
  gridVanDerWaerdenMax_eq_iff.mpr
    ⟨gridMonoArrows_three_five_three, not_gridMonoArrows_three_five_four⟩

/-- Every `3 × w` grid of width `w ≥ 5` satisfies `3 ≤ L_{vdW}(3, w)`. -/
theorem gridVanDerWaerdenMax_three_ge_three {w : ℕ} (hw : 5 ≤ w) :
    3 ≤ gridVanDerWaerdenMax 3 w :=
  calc
    3 = gridVanDerWaerdenMax 3 5 := gridVanDerWaerdenMax_three_five.symm
    _ ≤ gridVanDerWaerdenMax 3 w := gridVanDerWaerdenMax_mono le_rfl hw

end GridThreeFive

end Papers.arxiv_2207_00533
