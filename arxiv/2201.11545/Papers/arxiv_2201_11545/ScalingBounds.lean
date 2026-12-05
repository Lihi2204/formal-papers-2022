module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.DehnAndAlmostInt
public import Papers.arxiv_2201_11545.HypercuboidCoordBound
import Mathlib.Tactic

/-!
# Diophantine Rescaling Bounds for Rectangle and Hypercuboid Tilings

Formalization of the Diophantine rescaling theorems for square, similar-rectangle, hypercube,
and similar-hypercuboid tilings from *Tiling of rectangles with squares and related problems via
Diophantine approximation* (`arXiv:2201.11545`). All results are proved under standard Lean
axioms.

## Main declarations

- `square_tiling_rescale_integer_sides` (`Theorem intro_tilebysquare` = `Theorem defeatbyconway`):
  rescaling an `n`-square rectangle tiling to integer sides with longest side at most `4 ^ n`.
- `rectangle_tiling_similar_rescale_integer_sides` (`Theorem intro_scaleqrect` =
  `Theorem scaleqrect`): rescaling an `n`-tile rectangle tiling of aspect ratios `p_i / q_i` to
  integer multiples of `(p_i, q_i)` with longest side at most `8 ^ n * ∏ max p_i q_i`.
- `hypercuboid_hypercube_tiling_rescale` (`Theorem h:intro_hypercubesbound` =
  `Theorem h:hypercubesbound`) and `hypercuboid_hypercube_tiling_rescale_four_pow` (Remark):
  rescaling a `d`-dimensional (`d ≥ 2`) hypercube tiling to integer sides with shortest side at
  most `4 ^ (2 * (n - 1) / d + 1)` and longest side at most `n * 4 ^ (2 * (n - 1) / d + 1)` (as
  well as longest side at most `4 ^ n`).
- `hypercuboid_similar_tiling_rescale` (Theorem `main.tex:1274-1321`): rescaling a `d`-dimensional
  (`d ≥ 2`) tiling by hypercuboids similar to `q_k` to integer multiples of `q_k` with longest
  side at most `8 ^ n * ∏ max q_{k, i} q_{k, j}`.

## Source correspondence

- `main.tex:178-181`, `823-840` (`Theorem intro_tilebysquare` / `defeatbyconway`).
- `main.tex:243-252`, `1191-1218` (`Theorem intro_scaleqrect` / `scaleqrect`).
- `main.tex:267-272`, `1239-1269` (`Theorem h:intro_hypercubesbound` / `h:hypercubesbound`).
- `main.tex:1274-1321` (Theorem on rescaling tilings by similar hypercuboids).
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Normalization, Coordinate Counting, and Pullback Helpers -/

private theorem lower_mem_boxCoords {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    (hπ : π.IsPartition) (k : Fin d) : C.lower k ∈ boxCoords π k := by
  have hcov : (⋃ B ∈ π.boxes, Box.Icc B) = Box.Icc C :=
    (prepartition_isPartition_iff_closed_tiling π).mp hπ
  have hmem : C.lower ∈ ⋃ B ∈ π.boxes, Box.Icc B := by rw [hcov]; exact C.lower_mem_Icc
  rcases Set.mem_iUnion₂.mp hmem with ⟨B, hB, hBIcc⟩
  have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
  exact mem_boxCoords.mpr ⟨B, hB, Or.inl (le_antisymm (hle.1 k) (hBIcc.1 k))⟩

private theorem upper_mem_boxCoords {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    (hπ : π.IsPartition) (k : Fin d) : C.upper k ∈ boxCoords π k := by
  obtain ⟨B, hB, hBC⟩ := hπ C.upper C.upper_mem
  have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
  exact mem_boxCoords.mpr ⟨B, hB, Or.inr (le_antisymm (hBC k).2 (hle.2 k))⟩

private def normScaleBox {d : ℕ} (v : Fin d → ℝ) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (B : Box (Fin d)) : Box (Fin d) :=
  boxScale t₂ ht₂ (boxScale t₁ ht₁ (boxTranslate v B))

private noncomputable def normScalePrepartition {d : ℕ} (v : Fin d → ℝ) (t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {C : Box (Fin d)} (π : Prepartition C) :
    Prepartition (normScaleBox v t₁ t₂ ht₁ ht₂ C) :=
  prepartitionScale t₂ ht₂ (prepartitionScale t₁ ht₁ (prepartitionTranslate v π))

private theorem normScaleBox_injective {d : ℕ} (v : Fin d → ℝ) (t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) :
    Function.Injective (normScaleBox v t₁ t₂ ht₁ ht₂) :=
  (boxScale_injective t₂ ht₂).comp ((boxScale_injective t₁ ht₁).comp (boxTranslate_injective v))

private theorem mem_normScalePrepartition {d : ℕ} {v : Fin d → ℝ} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁} {ht₂ : 0 < t₂} {C : Box (Fin d)} {π : Prepartition C} {B₂ : Box (Fin d)} :
    B₂ ∈ (normScalePrepartition v t₁ t₂ ht₁ ht₂ π).boxes ↔
      ∃ B ∈ π.boxes, normScaleBox v t₁ t₂ ht₁ ht₂ B = B₂ := by
  dsimp only [normScalePrepartition]
  rw [Prepartition.mem_boxes, mem_prepartitionScale]
  constructor
  · rintro ⟨B₁, hB₁, rfl⟩
    rw [mem_prepartitionScale] at hB₁; rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    rw [mem_prepartitionTranslate] at hB₀; rcases hB₀ with ⟨B, hB, rfl⟩
    exact ⟨B, (Prepartition.mem_boxes _).mp hB, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    refine ⟨boxScale t₁ ht₁ (boxTranslate v B), mem_prepartitionScale.mpr ?_, rfl⟩
    exact ⟨boxTranslate v B, mem_prepartitionTranslate.mpr ⟨B, (Prepartition.mem_boxes _).mpr hB,
      rfl⟩, rfl⟩

private theorem isPartition_normScalePrepartition {d : ℕ} {v : Fin d → ℝ} {t₁ t₂ : ℝ}
    {ht₁ : 0 < t₁} {ht₂ : 0 < t₂} {C : Box (Fin d)} {π : Prepartition C}
    (hπ : π.IsPartition) :
    (normScalePrepartition v t₁ t₂ ht₁ ht₂ π).IsPartition :=
  isPartition_prepartitionScale t₂ ht₂
    (isPartition_prepartitionScale t₁ ht₁ (isPartition_prepartitionTranslate v hπ))

private theorem boxCoords_card_normScalePrepartition {d : ℕ} (v : Fin d → ℝ) (t₁ t₂ : ℝ)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {C : Box (Fin d)} (π : Prepartition C) (k : Fin d) :
    (boxCoords (normScalePrepartition v t₁ t₂ ht₁ ht₂ π) k).card = (boxCoords π k).card := by
  classical
  let f : ℝ → ℝ := fun x ↦ t₂ * (t₁ * (x + v k))
  have himg : boxCoords (normScalePrepartition v t₁ t₂ ht₁ ht₂ π) k = (boxCoords π k).image f := by
    ext x
    simp only [mem_boxCoords, Finset.mem_image, mem_normScalePrepartition]
    constructor
    · rintro ⟨B', ⟨B, hB, rfl⟩, rfl | rfl⟩
      · exact ⟨B.lower k, ⟨B, hB, Or.inl rfl⟩, by simp [f, normScaleBox]⟩
      · exact ⟨B.upper k, ⟨B, hB, Or.inr rfl⟩, by simp [f, normScaleBox]⟩
    · rintro ⟨y, ⟨B, hB, rfl | rfl⟩, rfl⟩
      · exact ⟨normScaleBox v t₁ t₂ ht₁ ht₂ B, ⟨B, hB, rfl⟩,
          Or.inl (by simp [f, normScaleBox])⟩
      · exact ⟨normScaleBox v t₁ t₂ ht₁ ht₂ B, ⟨B, hB, rfl⟩,
          Or.inr (by simp [f, normScaleBox])⟩
  have hinj : Function.Injective f :=
    (mul_right_injective₀ ht₂.ne').comp
      ((mul_right_injective₀ ht₁.ne').comp (add_left_injective (v k)))
  rw [himg, Finset.card_image_of_injective _ hinj]

private theorem normScaleBox_side {d : ℕ} (v : Fin d → ℝ) (t₁ t₂ : ℝ) (ht₁ : 0 < t₁)
    (ht₂ : 0 < t₂) (B : Box (Fin d)) (k : Fin d) :
    (normScaleBox v t₁ t₂ ht₁ ht₂ B).upper k - (normScaleBox v t₁ t₂ ht₁ ht₂ B).lower k =
      (t₂ * t₁) * (B.upper k - B.lower k) := by
  simp only [normScaleBox, boxScale_upper, boxScale_lower, boxTranslate_upper,
    boxTranslate_lower]
  ring

private theorem normScaleBox_ambient_lower {d : ℕ} (t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (C : Box (Fin d)) (k : Fin d) :
    (normScaleBox (fun j ↦ -C.lower j) t₁ t₂ ht₁ ht₂ C).lower k = 0 := by
  simp [normScaleBox]

private theorem normScaleBox_ambient_upper_unit {d : ℕ} (t₂ : ℝ) (ht₂ : 0 < t₂)
    (C : Box (Fin d)) (i : Fin d) :
    (normScaleBox (fun j ↦ -C.lower j) (1 / (C.upper i - C.lower i)) t₂
      (one_div_pos.mpr (sub_pos.mpr (C.lower_lt_upper i))) ht₂ C).upper i = t₂ := by
  have hne : C.upper i - C.lower i ≠ 0 := (sub_pos.mpr (C.lower_lt_upper i)).ne'
  simp only [normScaleBox, boxScale_upper, boxTranslate_upper]
  rw [← sub_eq_add_neg, one_div_mul_cancel hne, mul_one]

private theorem sdiff_zero_one_card_add_three_le {d : ℕ} {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) {i j : Fin d}
    (hi0 : C.lower i = 0) (hj0 : C.lower j = 0) (hi1 : C.upper i = 1) :
    ((boxCoords π i ∪ boxCoords π j) \ {0, 1}).card + 3 ≤
      (boxCoords π i).card + (boxCoords π j).card := by
  classical
  have h0i : (0 : ℝ) ∈ boxCoords π i := hi0 ▸ lower_mem_boxCoords hπ i
  have h0j : (0 : ℝ) ∈ boxCoords π j := hj0 ▸ lower_mem_boxCoords hπ j
  have h1i : (1 : ℝ) ∈ boxCoords π i := hi1 ▸ upper_mem_boxCoords hπ i
  have hsub : ({0, 1} : Finset ℝ) ⊆ boxCoords π i ∪ boxCoords π j := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_union_left _ h0i
    · exact Finset.mem_union_left _ h1i
  have hinter : 1 ≤ (boxCoords π i ∩ boxCoords π j).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_inter.mpr ⟨h0i, h0j⟩⟩
  have hunion_inter := Finset.card_union_add_card_inter (boxCoords π i) (boxCoords π j)
  have hpair_card : ({0, 1} : Finset ℝ).card = 2 := Finset.card_pair (by norm_num)
  have hsdiff :
      ((boxCoords π i ∪ boxCoords π j) \ {0, 1}).card + ({0, 1} : Finset ℝ).card =
        (boxCoords π i ∪ boxCoords π j).card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hsub]
  omega

private theorem distToInt_mul_lt_quarter_of_mem_union {q : ℕ} (S₁ S₂ : Finset ℝ)
    (hq : ∀ a ∈ (S₁ ∪ S₂) \ {0, 1}, Real.distToInt ((q : ℝ) * a) < 1 / 4) :
    ∀ a ∈ S₁ ∪ S₂, Real.distToInt ((q : ℝ) * a) < 1 / 4 := by
  classical
  intro a ha
  by_cases ha01 : a = 0 ∨ a = 1
  · rcases ha01 with rfl | rfl
    · simp [Real.distToInt_zero]
    · have hcast : ((q : ℝ) * 1) = ((q : ℤ) : ℝ) := by simp
      rw [hcast, Real.distToInt_intCast]
      norm_num
  · refine hq a (Finset.mem_sdiff.mpr ⟨ha, ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha01

private noncomputable def pullOn {α β γ : Type*} (f : α → β) (S : Set α) (g : α → γ)
    (d₀ : γ) (y : β) : γ := by
  classical
  exact if h : ∃ x ∈ S, f x = y then g h.choose else d₀

private theorem pullOn_apply {α β γ : Type*} {f : α → β} {S : Set α}
    (hinj : Set.InjOn f S) (g : α → γ) (d₀ : γ) {x : α} (hx : x ∈ S) :
    pullOn f S g d₀ (f x) = g x := by
  classical
  have hex : ∃ x' ∈ S, f x' = f x := ⟨x, hx, rfl⟩
  rw [pullOn, dite_eq_left hex]
  congr 1
  exact hinj hex.choose_spec.1 hx hex.choose_spec.2

/-! ### 2D Cross-Section Slicing for `d ≥ 2` -/

private def projBox {d : ℕ} (i₀ i₁ : Fin d) (B : Box (Fin d)) : Box (Fin 2) where
  lower := fun idx ↦ if idx = 0 then B.lower i₀ else B.lower i₁
  upper := fun idx ↦ if idx = 0 then B.upper i₀ else B.upper i₁
  lower_lt_upper := fun idx ↦ by fin_cases idx <;> exact B.lower_lt_upper _

@[simp] private theorem projBox_lower_zero {d : ℕ} (i₀ i₁ : Fin d) (B : Box (Fin d)) :
    (projBox i₀ i₁ B).lower 0 = B.lower i₀ := rfl

@[simp] private theorem projBox_lower_one {d : ℕ} (i₀ i₁ : Fin d) (B : Box (Fin d)) :
    (projBox i₀ i₁ B).lower 1 = B.lower i₁ := rfl

@[simp] private theorem projBox_upper_zero {d : ℕ} (i₀ i₁ : Fin d) (B : Box (Fin d)) :
    (projBox i₀ i₁ B).upper 0 = B.upper i₀ := rfl

@[simp] private theorem projBox_upper_one {d : ℕ} (i₀ i₁ : Fin d) (B : Box (Fin d)) :
    (projBox i₀ i₁ B).upper 1 = B.upper i₁ := rfl

private def liftSlicePt {d : ℕ} (i₀ i₁ : Fin d) (z : Fin d → ℝ) (x : Fin 2 → ℝ) :
    Fin d → ℝ :=
  fun k ↦ if k = i₀ then x 0 else if k = i₁ then x 1 else z k

private noncomputable def sliceBoxes {d : ℕ} {C : Box (Fin d)} (π : Prepartition C)
    (i₀ i₁ : Fin d) (B₀ : Box (Fin d)) : Finset (Box (Fin d)) := by
  classical
  exact π.boxes.filter fun B ↦
    ∀ k, k ≠ i₀ → k ≠ i₁ →
      B.lower k < (B₀.lower k + B₀.upper k) / 2 ∧
        (B₀.lower k + B₀.upper k) / 2 ≤ B.upper k

private theorem self_mem_sliceBoxes {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    (i₀ i₁ : Fin d) {B₀ : Box (Fin d)} (hB₀ : B₀ ∈ π.boxes) :
    B₀ ∈ sliceBoxes π i₀ i₁ B₀ := by
  classical
  refine Finset.mem_filter.mpr ⟨hB₀, fun k _ _ ↦ ?_⟩
  have hlt := B₀.lower_lt_upper k
  exact ⟨by linarith, by linarith⟩

private theorem liftSlicePt_mem_box_iff {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) {B₀ : Box (Fin d)} {x : Fin 2 → ℝ}
    {B : Box (Fin d)} (hB : B ∈ π.boxes) :
    liftSlicePt i₀ i₁ (fun k ↦ (B₀.lower k + B₀.upper k) / 2) x ∈ B ↔
      B ∈ sliceBoxes π i₀ i₁ B₀ ∧ x ∈ projBox i₀ i₁ B := by
  classical
  constructor
  · intro hxB
    refine ⟨Finset.mem_filter.mpr ⟨hB, fun k hk0 hk1 ↦ ?_⟩, fun idx ↦ ?_⟩
    · simpa [liftSlicePt, hk0, hk1] using hxB k
    · fin_cases idx
      · simpa [liftSlicePt, projBox] using hxB i₀
      · simpa [liftSlicePt, hne.symm, projBox] using hxB i₁
  · rintro ⟨hBS, hxproj⟩ k
    have hfilt := (Finset.mem_filter.mp hBS).2
    by_cases hk0 : k = i₀
    · subst hk0; simpa [liftSlicePt, projBox] using hxproj 0
    · by_cases hk1 : k = i₁
      · subst hk1; simpa [liftSlicePt, hne.symm, projBox] using hxproj 1
      · simpa [liftSlicePt, hk0, hk1] using hfilt k hk0 hk1

private theorem projBox_injOn_sliceBoxes {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) (B₀ : Box (Fin d)) :
    Set.InjOn (projBox i₀ i₁) (sliceBoxes π i₀ i₁ B₀ : Set (Box (Fin d))) := by
  classical
  intro B₁ hB₁ B₂ hB₂ heq
  have hB₁m : B₁ ∈ π.boxes := (Finset.mem_filter.mp hB₁).1
  have hB₂m : B₂ ∈ π.boxes := (Finset.mem_filter.mp hB₂).1
  let x : Fin 2 → ℝ := (projBox i₀ i₁ B₁).upper
  have hx₁ : x ∈ projBox i₀ i₁ B₁ := (projBox i₀ i₁ B₁).upper_mem
  have hx₂ : x ∈ projBox i₀ i₁ B₂ := heq ▸ hx₁
  exact π.eq_of_mem_of_mem hB₁m hB₂m
    ((liftSlicePt_mem_box_iff hne hB₁m).mpr ⟨hB₁, hx₁⟩)
    ((liftSlicePt_mem_box_iff hne hB₂m).mpr ⟨hB₂, hx₂⟩)

private noncomputable def slicePrepartition {d : ℕ} {C : Box (Fin d)} (π : Prepartition C)
    {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) (B₀ : Box (Fin d)) :
    Prepartition (projBox i₀ i₁ C) := by
  classical
  refine ⟨(sliceBoxes π i₀ i₁ B₀).image (projBox i₀ i₁), ?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨B, hB, rfl⟩
    have hle := Box.le_iff_bounds.mp (π.le_of_mem (Finset.mem_filter.mp hB).1)
    rw [Box.le_iff_bounds]
    refine ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩ <;> fin_cases idx <;> first | exact hle.1 _ | exact hle.2 _
  · intro J₁ hJ₁ J₂ hJ₂ hJne
    rcases Finset.mem_image.mp hJ₁ with ⟨B₁, hB₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨B₂, hB₂, rfl⟩
    have hBne : B₁ ≠ B₂ := fun h ↦ hJne (h ▸ rfl)
    have hB₁m : B₁ ∈ π.boxes := (Finset.mem_filter.mp hB₁).1
    have hB₂m : B₂ ∈ π.boxes := (Finset.mem_filter.mp hB₂).1
    change Disjoint ((projBox i₀ i₁ B₁ : Box (Fin 2)) : Set (Fin 2 → ℝ)) (projBox i₀ i₁ B₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hBne (π.eq_of_mem_of_mem hB₁m hB₂m
      ((liftSlicePt_mem_box_iff hne hB₁m).mpr ⟨hB₁, hx₁⟩)
      ((liftSlicePt_mem_box_iff hne hB₂m).mpr ⟨hB₂, hx₂⟩))

private theorem mem_slicePrepartition {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁) {B₀ : Box (Fin d)} {J : Box (Fin 2)} :
    J ∈ (slicePrepartition π hne B₀).boxes ↔
      ∃ B ∈ sliceBoxes π i₀ i₁ B₀, projBox i₀ i₁ B = J := by
  classical
  simp [slicePrepartition]

private theorem isPartition_slicePrepartition {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    (hπ : π.IsPartition) {i₀ i₁ : Fin d} (hne : i₀ ≠ i₁)
    {B₀ : Box (Fin d)} (hB₀ : B₀ ∈ π.boxes) :
    (slicePrepartition π hne B₀).IsPartition := by
  intro x hx
  let z : Fin d → ℝ := fun k ↦ (B₀.lower k + B₀.upper k) / 2
  have hle₀ := Box.le_iff_bounds.mp (π.le_of_mem hB₀)
  have hptC : liftSlicePt i₀ i₁ z x ∈ C := fun k ↦ by
    by_cases hk0 : k = i₀
    · subst hk0; simpa [liftSlicePt, projBox] using hx 0
    · by_cases hk1 : k = i₁
      · subst hk1; simpa [liftSlicePt, hne.symm, projBox] using hx 1
      · have hlt := B₀.lower_lt_upper k
        simp only [liftSlicePt, hk0, hk1, ↓reduceIte, Set.mem_Ioc]
        exact ⟨lt_of_le_of_lt (hle₀.1 k) (by dsimp [z]; linarith),
          le_trans (by dsimp [z]; linarith) (hle₀.2 k)⟩
  obtain ⟨B, hB, hptB⟩ := hπ (liftSlicePt i₀ i₁ z x) hptC
  obtain ⟨hBS, hxB⟩ := (liftSlicePt_mem_box_iff hne hB).mp hptB
  exact ⟨projBox i₀ i₁ B, (mem_slicePrepartition hne).mpr ⟨B, hBS, rfl⟩, hxB⟩

private theorem normScaleBox_projBox_distToInt {d : ℕ} (v : Fin d → ℝ) (t₁ : ℝ) (ht₁ : 0 < t₁)
    (q : ℕ) (hqpos : (0 : ℝ) < (q : ℝ)) {C : Box (Fin d)} {π : Prepartition C}
    {i₀ i₁ : Fin d}
    (hq : ∀ a ∈ (boxCoords (normScalePrepartition v t₁ 1 ht₁ zero_lt_one π) i₀ ∪
        boxCoords (normScalePrepartition v t₁ 1 ht₁ zero_lt_one π) i₁) \ {0, 1},
      Real.distToInt ((q : ℝ) * a) < 1 / 4) :
    ∀ B ∈ π.boxes, ∀ idx : Fin 2,
      Real.distToInt
          ((projBox i₀ i₁ (normScaleBox v t₁ (q : ℝ) ht₁ hqpos B)).lower idx) < 1 / 4 ∧
      Real.distToInt
          ((projBox i₀ i₁ (normScaleBox v t₁ (q : ℝ) ht₁ hqpos B)).upper idx) < 1 / 4 := by
  let π₁ := normScalePrepartition v t₁ 1 ht₁ zero_lt_one π
  have hall := distToInt_mul_lt_quarter_of_mem_union (boxCoords π₁ i₀) (boxCoords π₁ i₁) hq
  intro B hB idx
  let B₁ := normScaleBox v t₁ 1 ht₁ zero_lt_one B
  have hB₁_mem : B₁ ∈ π₁.boxes := mem_normScalePrepartition.mpr ⟨B, hB, rfl⟩
  have h_axis : ∀ r : Fin d, (r = i₀ ∨ r = i₁) →
      Real.distToInt ((normScaleBox v t₁ (q : ℝ) ht₁ hqpos B).lower r) < 1 / 4 ∧
      Real.distToInt ((normScaleBox v t₁ (q : ℝ) ht₁ hqpos B).upper r) < 1 / 4 := by
    intro r hr
    have hlo_eq : (normScaleBox v t₁ (q : ℝ) ht₁ hqpos B).lower r = (q : ℝ) * B₁.lower r := by
      simp [normScaleBox, B₁]
    have hhi_eq : (normScaleBox v t₁ (q : ℝ) ht₁ hqpos B).upper r = (q : ℝ) * B₁.upper r := by
      simp [normScaleBox, B₁]
    rw [hlo_eq, hhi_eq]
    rcases hr with rfl | rfl
    · exact ⟨hall _ (Finset.mem_union_left _ (mem_boxCoords.mpr ⟨B₁, hB₁_mem, Or.inl rfl⟩)),
        hall _ (Finset.mem_union_left _ (mem_boxCoords.mpr ⟨B₁, hB₁_mem, Or.inr rfl⟩))⟩
    · exact ⟨hall _ (Finset.mem_union_right _ (mem_boxCoords.mpr ⟨B₁, hB₁_mem, Or.inl rfl⟩)),
        hall _ (Finset.mem_union_right _ (mem_boxCoords.mpr ⟨B₁, hB₁_mem, Or.inr rfl⟩))⟩
  fin_cases idx
  · exact h_axis i₀ (Or.inl rfl)
  · exact h_axis i₁ (Or.inr rfl)

/-! ### Hypercube Tilings in Dimension `d ≥ 2` and Planar Squares -/

private theorem hypercuboid_hypercube_tiling_rescale_of_axes {d : ℕ}
    {C : Box (Fin d)} {π : Prepartition C} (hπ : π.IsPartition)
    (hcube : ∀ B ∈ π.boxes, IsHypercube B) {i j : Fin d} (hij : i ≠ j) :
    ∃ q : ℕ, 1 ≤ q ∧
      ∃ n₀ : ℕ, n₀ + 3 ≤ (boxCoords π i).card + (boxCoords π j).card ∧ q ≤ 4 ^ n₀ ∧
      ∃ t : ℝ, ∃ ht : 0 < t, t = (q : ℝ) * (1 / (C.upper i - C.lower i)) ∧
        (boxScale t ht C).upper i - (boxScale t ht C).lower i = (q : ℝ) ∧
        ∀ B ∈ (prepartitionScale t ht π).boxes,
          ∃ m : ℕ, 0 < m ∧ ∀ k : Fin d, B.upper k - B.lower k = (m : ℝ) := by
  classical
  let v : Fin d → ℝ := fun k ↦ -C.lower k
  let w : ℝ := C.upper i - C.lower i
  have hw : 0 < w := sub_pos.mpr (C.lower_lt_upper i)
  have hwinv : 0 < 1 / w := one_div_pos.mpr hw
  let C₁ := normScaleBox v (1 / w) 1 hwinv zero_lt_one C
  let π₁ := normScalePrepartition v (1 / w) 1 hwinv zero_lt_one π
  have hπ₁ : π₁.IsPartition := isPartition_normScalePrepartition hπ
  have hC₁_lo_i : C₁.lower i = 0 := normScaleBox_ambient_lower _ _ _ _ C i
  have hC₁_lo_j : C₁.lower j = 0 := normScaleBox_ambient_lower _ _ _ _ C j
  have hC₁_hi_i : C₁.upper i = 1 := normScaleBox_ambient_upper_unit 1 zero_lt_one C i
  let S : Finset ℝ := (boxCoords π₁ i ∪ boxCoords π₁ j) \ {0, 1}
  have hS_add : S.card + 3 ≤ (boxCoords π i).card + (boxCoords π j).card := by
    have h1 := sdiff_zero_one_card_add_three_le hπ₁ hC₁_lo_i hC₁_lo_j hC₁_hi_i
    rwa [boxCoords_card_normScalePrepartition, boxCoords_card_normScalePrepartition] at h1
  obtain ⟨q, hq1, hq_le, hqdist⟩ := dirichlet_simultaneous S (N := 4) (by norm_num)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let C₂ := normScaleBox v (1 / w) (q : ℝ) hwinv hqpos C
  let π₂ := normScalePrepartition v (1 / w) (q : ℝ) hwinv hqpos π
  have hπ₂ : π₂.IsPartition := isPartition_normScalePrepartition hπ
  have hdist₂ := normScaleBox_projBox_distToInt v (1 / w) hwinv q hqpos hqdist
  let t : ℝ := (q : ℝ) * (1 / w)
  have ht : 0 < t := mul_pos hqpos hwinv
  refine ⟨q, hq1, S.card, hS_add, hq_le, t, ht, rfl, ?_, ?_⟩
  · simp only [boxScale_upper, boxScale_lower, ← mul_sub]
    dsimp [t]; rw [mul_assoc, one_div_mul_cancel hw.ne', mul_one]
  · intro B' hB'
    rw [Prepartition.mem_boxes, mem_prepartitionScale] at hB'
    rcases hB' with ⟨B, hB, rfl⟩
    rw [← Prepartition.mem_boxes] at hB
    let B₂ := normScaleBox v (1 / w) (q : ℝ) hwinv hqpos B
    have hB₂_mem : B₂ ∈ π₂.boxes := mem_normScalePrepartition.mpr ⟨B, hB, rfl⟩
    let π_ij := slicePrepartition π₂ hij B₂
    have hπ_ij : π_ij.IsPartition := isPartition_slicePrepartition hπ₂ hij hB₂_mem
    have hsq_ij : ∀ K ∈ π_ij.boxes, IsSquare K := by
      intro K hK
      rcases (mem_slicePrepartition hij).mp hK with ⟨B₃, hB₃, rfl⟩
      rcases mem_normScalePrepartition.mp (Finset.mem_filter.mp hB₃).1 with ⟨B₀, hB₀, rfl⟩
      rw [isSquare_def, projBox_upper_zero, projBox_lower_zero, projBox_upper_one,
        projBox_lower_one, normScaleBox_side, normScaleBox_side,
        (isHypercube_def B₀).mp (hcube B₀ hB₀) i j]
    have hrect_ij : (∃ m n : ℤ, (projBox i j C₂).lower 0 = m ∧ (projBox i j C₂).upper 0 = n) ∨
        (∃ m n : ℤ, (projBox i j C₂).lower 1 = m ∧ (projBox i j C₂).upper 1 = n) :=
      Or.inl ⟨0, (q : ℤ),
        by rw [projBox_lower_zero, Int.cast_zero]; exact normScaleBox_ambient_lower _ _ _ _ C i,
        by
          rw [projBox_upper_zero, Int.cast_natCast]
          exact normScaleBox_ambient_upper_unit (q : ℝ) hqpos C i⟩
    have hdist_ij : ∀ K ∈ π_ij.boxes, ∀ idx : Fin 2,
        Real.distToInt (K.lower idx) < 1 / 4 ∧ Real.distToInt (K.upper idx) < 1 / 4 := by
      intro K hK idx
      rcases (mem_slicePrepartition hij).mp hK with ⟨B₃, hB₃, rfl⟩
      rcases mem_normScalePrepartition.mp (Finset.mem_filter.mp hB₃).1 with ⟨B₀, hB₀, rfl⟩
      exact hdist₂ B₀ hB₀ idx
    have hproj_mem : projBox i j B₂ ∈ π_ij.boxes :=
      (mem_slicePrepartition hij).mpr ⟨B₂, self_mem_sliceBoxes i j hB₂_mem, rfl⟩
    obtain ⟨m, hm_pos, hm0, _⟩ := square_tiling_integer_sides_of_distToInt_lt_quarter
      hπ_ij hsq_ij hrect_ij hdist_ij (projBox i j B₂) hproj_mem
    refine ⟨m, hm_pos, fun k ↦ ?_⟩
    calc (boxScale t ht B).upper k - (boxScale t ht B).lower k
        = t * (B.upper k - B.lower k) := by simp [← mul_sub]
      _ = t * (B.upper i - B.lower i) := by rw [(isHypercube_def B).mp (hcube B hB) k i]
      _ = B₂.upper i - B₂.lower i :=
          (normScaleBox_side v (1 / w) (q : ℝ) hwinv hqpos B i).symm
      _ = (m : ℝ) := by simpa using hm0

/-- Theorems `h:intro_hypercubesbound` and `h:hypercubesbound` (`main.tex:267-272, 1239-1264`):
any tiling of a `d`-dimensional hypercuboid `C` (`2 ≤ d`) by `n` hypercubes admits a positive
scaling in which every tile has positive integer side length, at least one side of `C` has length
at most `4 ^ (2 * (n - 1) / d + 1)`, and every side of `C` has length at most
`n * 4 ^ (2 * (n - 1) / d + 1)`. -/
theorem hypercuboid_hypercube_tiling_rescale {d : ℕ} (hd : 2 ≤ d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) (hcube : ∀ B ∈ π.boxes, IsHypercube B) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      (∃ i : Fin d, (boxScale t ht C).upper i - (boxScale t ht C).lower i ≤
        (4 : ℝ) ^ (2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1)) ∧
      (∀ k : Fin d, (boxScale t ht C).upper k - (boxScale t ht C).lower k ≤
        (π.boxes.card : ℝ) * (4 : ℝ) ^ (2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1)) ∧
      ∀ B ∈ (prepartitionScale t ht π).boxes,
        ∃ m : ℕ, 0 < m ∧ ∀ k : Fin d, B.upper k - B.lower k = (m : ℝ) := by
  obtain ⟨i, j, hij, hpair⟩ := hypercuboid_tiling_coord_pair_bound hd hπ
  obtain ⟨q, _, n₀, hn₀_add, hq_le, t, ht, _, hi_side, htiles⟩ :=
    hypercuboid_hypercube_tiling_rescale_of_axes hπ hcube hij
  have hn₀_real : (n₀ : ℝ) ≤ 2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1 := by
    have hcast : (n₀ : ℝ) + 3 ≤ ((boxCoords π i).card + (boxCoords π j).card : ℝ) := by
      exact_mod_cast hn₀_add
    linarith
  have hq_rpow : (q : ℝ) ≤ (4 : ℝ) ^ (2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1) := by
    calc (q : ℝ) ≤ ((4 ^ n₀ : ℕ) : ℝ) := by exact_mod_cast hq_le
      _ = (4 : ℝ) ^ n₀ := by push_cast; rfl
      _ = (4 : ℝ) ^ (n₀ : ℝ) := (Real.rpow_natCast 4 n₀).symm
      _ ≤ (4 : ℝ) ^ (2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hn₀_real
  have hi_bound : (boxScale t ht C).upper i - (boxScale t ht C).lower i ≤
      (4 : ℝ) ^ (2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 1) := by
    rw [hi_side]; exact hq_rpow
  refine ⟨t, ht, ⟨i, hi_bound⟩, fun k ↦ ?_, htiles⟩
  have hd_pos : 0 < d := by omega
  have hlong := hypercuboid_longest_le_card_mul_shortest hd_pos hπ hcube k i
  have hscaled : (boxScale t ht C).upper k - (boxScale t ht C).lower k ≤
      (π.boxes.card : ℝ) * ((boxScale t ht C).upper i - (boxScale t ht C).lower i) := by
    simp only [boxScale_upper, boxScale_lower, ← mul_sub]
    calc t * (C.upper k - C.lower k)
        ≤ t * ((π.boxes.card : ℝ) * (C.upper i - C.lower i)) :=
          mul_le_mul_of_nonneg_left hlong ht.le
      _ = (π.boxes.card : ℝ) * (t * (C.upper i - C.lower i)) := by ring
  exact hscaled.trans (mul_le_mul_of_nonneg_left hi_bound (Nat.cast_nonneg _))

/-- Remark following Theorem `h:hypercubesbound` (`main.tex:1266-1269`): any tiling of a
`d`-dimensional hypercuboid `C` (`2 ≤ d`) by `n` hypercubes also admits a positive scaling with
longest side length at most `4 ^ n` such that all hypercube tiles have positive integer side
lengths. -/
theorem hypercuboid_hypercube_tiling_rescale_four_pow {d : ℕ} (hd : 2 ≤ d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) (hcube : ∀ B ∈ π.boxes, IsHypercube B) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      (∀ k : Fin d, (boxScale t ht C).upper k - (boxScale t ht C).lower k ≤
        (4 : ℝ) ^ π.boxes.card) ∧
      ∀ B ∈ (prepartitionScale t ht π).boxes,
        ∃ m : ℕ, 0 < m ∧ ∀ k : Fin d, B.upper k - B.lower k = (m : ℝ) := by
  have hd_pos : 0 < d := by omega
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun k : Fin d ↦ C.upper k - C.lower k) huniv
  have her_ne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega)
  obtain ⟨j, hj_mem⟩ := her_ne
  have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
  obtain ⟨q, _, n₀, hn₀_add, hq_le, t, ht, _, hi_side, htiles⟩ :=
    hypercuboid_hypercube_tiling_rescale_of_axes hπ hcube hij
  have hsum := hypercuboid_tiling_coord_pair_le_n_add_three hd hπ i j hij
  have hn₀_le : n₀ ≤ π.boxes.card := by omega
  have hq_pow : (q : ℝ) ≤ (4 : ℝ) ^ π.boxes.card := by
    calc (q : ℝ) ≤ ((4 ^ n₀ : ℕ) : ℝ) := by exact_mod_cast hq_le
      _ = (4 : ℝ) ^ n₀ := by push_cast; rfl
      _ ≤ (4 : ℝ) ^ π.boxes.card := pow_le_pow_right₀ (by norm_num) hn₀_le
  refine ⟨t, ht, fun k ↦ ?_, htiles⟩
  calc (boxScale t ht C).upper k - (boxScale t ht C).lower k
      = t * (C.upper k - C.lower k) := by simp [← mul_sub]
    _ ≤ t * (C.upper i - C.lower i) :=
        mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k)) ht.le
    _ = (boxScale t ht C).upper i - (boxScale t ht C).lower i := by simp [← mul_sub]
    _ = (q : ℝ) := hi_side
    _ ≤ (4 : ℝ) ^ π.boxes.card := hq_pow

/-- Theorems `intro_tilebysquare` and `defeatbyconway` (`main.tex:178-181, 823-840`): any tiling of
a rectangle `R : Box (Fin 2)` by `n` squares admits a positive scaling with longest side length at
most `4 ^ n` such that every square tile has positive integer side length. -/
theorem square_tiling_rescale_integer_sides {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (hsq : ∀ B ∈ π.boxes, IsSquare B) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      max ((boxScale t ht R).upper 0 - (boxScale t ht R).lower 0)
        ((boxScale t ht R).upper 1 - (boxScale t ht R).lower 1) ≤ (4 : ℝ) ^ π.boxes.card ∧
      ∀ B ∈ (prepartitionScale t ht π).boxes,
        ∃ k : ℕ, 0 < k ∧ B.upper 0 - B.lower 0 = (k : ℝ) ∧ B.upper 1 - B.lower 1 = (k : ℝ) := by
  have hcube : ∀ B ∈ π.boxes, IsHypercube B := fun B hB ↦ (isHypercube_def B).mpr fun a b ↦ by
    have hs := (isSquare_def B).mp (hsq B hB)
    fin_cases a <;> fin_cases b <;> first | rfl | exact hs | exact hs.symm
  obtain ⟨t, ht, hbound, htiles⟩ := hypercuboid_hypercube_tiling_rescale_four_pow le_rfl hπ hcube
  refine ⟨t, ht, max_le (hbound 0) (hbound 1), fun B hB ↦ ?_⟩
  obtain ⟨k, hk_pos, hk⟩ := htiles B hB
  exact ⟨k, hk_pos, hk 0, hk 1⟩

/-! ### Similar-Hypercuboid and Similar-Rectangle Tilings -/

/-- Theorem `main.tex:1274-1321`: if a `d`-dimensional hypercuboid `C` (`2 ≤ d`) with longest side
along coordinate `i` is tiled by `n` hypercuboids similar to `q B 0 × ... × q B (d - 1)`
(`q B k > 0`), then for any coordinate `j ≠ i` there is a positive scaling of `C` with longest
side length at most `8 ^ n * ∏ B ∈ π.boxes, max (q B i) (q B j)` such that every tile `B` has
side lengths `s * q B k` for some positive integer `s`. -/
theorem hypercuboid_similar_tiling_rescale {d : ℕ} (hd : 2 ≤ d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) (q : Box (Fin d) → Fin d → ℕ)
    (hq_pos : ∀ B ∈ π.boxes, ∀ k : Fin d, 0 < q B k)
    (hsim : ∀ B ∈ π.boxes, IsSimilarTo B (q B)) (i : Fin d)
    (hi_long : ∀ k : Fin d, C.upper k - C.lower k ≤ C.upper i - C.lower i)
    (j : Fin d) (hj_ne : j ≠ i) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      (∀ k : Fin d, (boxScale t ht C).upper k - (boxScale t ht C).lower k ≤
        (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ)) ∧
      ∀ B ∈ π.boxes, ∃ s : ℕ, 0 < s ∧
        ∀ k : Fin d, (boxScale t ht B).upper k - (boxScale t ht B).lower k =
          ((s * q B k : ℕ) : ℝ) := by
  classical
  let v : Fin d → ℝ := fun k ↦ -C.lower k
  let w : ℝ := C.upper i - C.lower i
  have hw : 0 < w := sub_pos.mpr (C.lower_lt_upper i)
  have hwinv : 0 < 1 / w := one_div_pos.mpr hw
  let C₁ := normScaleBox v (1 / w) 1 hwinv zero_lt_one C
  let π₁ := normScalePrepartition v (1 / w) 1 hwinv zero_lt_one π
  have hπ₁ : π₁.IsPartition := isPartition_normScalePrepartition hπ
  have hC₁_lo_j : C₁.lower j = 0 := normScaleBox_ambient_lower _ _ _ _ C j
  have hC₁_lo_i : C₁.lower i = 0 := normScaleBox_ambient_lower _ _ _ _ C i
  have hC₁_hi_i : C₁.upper i = 1 := normScaleBox_ambient_upper_unit 1 zero_lt_one C i
  let B₁Of : Box (Fin d) → Box (Fin d) := fun B ↦ normScaleBox v (1 / w) 1 hwinv zero_lt_one B
  let S₀ : Finset ℝ := (boxCoords π₁ j ∪ boxCoords π₁ i) \ {0, 1}
  have hS₀_card : S₀.card ≤ π.boxes.card := by
    have hsum := hypercuboid_tiling_coord_pair_le_n_add_three hd hπ₁ j i hj_ne
    have hcard_eq : π₁.boxes.card = π.boxes.card := by
      simp [π₁, normScalePrepartition, prepartitionScale_card, prepartitionTranslate_card]
    have hcomm : S₀ = (boxCoords π₁ i ∪ boxCoords π₁ j) \ {0, 1} := by
      simp [S₀, Finset.union_comm]
    have h3 : S₀.card + 3 ≤ (boxCoords π₁ i).card + (boxCoords π₁ j).card := by
      rw [hcomm]; exact sdiff_zero_one_card_add_three_le hπ₁ hC₁_lo_i hC₁_lo_j hC₁_hi_i
    omega
  let S : Option π.boxes → Finset ℝ
    | none => S₀
    | some b => {((B₁Of b.1).upper i - (B₁Of b.1).lower i) / (q b.1 i : ℝ)}
  let m : Option π.boxes → ℕ
    | none => 4
    | some b => 2 * max (q b.1 i) (q b.1 j)
  have hm_pos : ∀ x : Option π.boxes, 0 < m x
    | none => by norm_num
    | some b => Nat.mul_pos (by norm_num) (lt_of_lt_of_le (hq_pos b.1 b.2 i) (le_max_left _ _))
  obtain ⟨q_dir, hq1, hq_le, hqdist⟩ := dirichlet_simultaneous_varied S m hm_pos
  have hqpos : (0 : ℝ) < (q_dir : ℝ) := Nat.cast_pos.mpr (by omega)
  let C₂ := normScaleBox v (1 / w) (q_dir : ℝ) hwinv hqpos C
  let π₂ := normScalePrepartition v (1 / w) (q_dir : ℝ) hwinv hqpos π
  have hπ₂ : π₂.IsPartition := isPartition_normScalePrepartition hπ
  let T : Box (Fin d) → Box (Fin d) := fun B ↦ normScaleBox v (1 / w) (q_dir : ℝ) hwinv hqpos B
  have hT_inj : Function.Injective T := normScaleBox_injective v (1 / w) (q_dir : ℝ) hwinv hqpos
  let t : ℝ := (q_dir : ℝ) * (1 / w)
  have ht : 0 < t := mul_pos hqpos hwinv
  have hprod_nat : ∏ x : Option π.boxes, m x ^ (S x).card =
      4 ^ S₀.card * ∏ B ∈ π.boxes, (2 * max (q B i) (q B j)) := by
    rw [Fintype.prod_option]; congr 1
    have hsub : ∀ b : π.boxes, m (some b) ^ (S (some b)).card = 2 * max (q b.1 i) (q b.1 j) :=
      fun b ↦ by simp [S, m]
    simp_rw [hsub]
    exact Finset.prod_coe_sort π.boxes (fun B ↦ 2 * max (q B i) (q B j))
  have hq_real : (q_dir : ℝ) ≤
      (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ) := by
    have hle_prod : (q_dir : ℝ) ≤
        (4 : ℝ) ^ S₀.card * ∏ B ∈ π.boxes, ((2 * max (q B i) (q B j) : ℕ) : ℝ) := by
      exact_mod_cast hq_le.trans_eq hprod_nat
    have hsplit : ∏ B ∈ π.boxes, ((2 * max (q B i) (q B j) : ℕ) : ℝ) =
        (2 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_max, Finset.prod_mul_distrib,
        Finset.prod_const]
    rw [hsplit] at hle_prod
    have h4_le : (4 : ℝ) ^ S₀.card ≤ (4 : ℝ) ^ π.boxes.card :=
      pow_le_pow_right₀ (by norm_num) hS₀_card
    have hprod_nn : 0 ≤ ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ le_max_of_le_left (Nat.cast_nonneg _)
    calc (q_dir : ℝ)
        ≤ (4 : ℝ) ^ S₀.card * ((2 : ℝ) ^ π.boxes.card *
            ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ)) := hle_prod
      _ ≤ (4 : ℝ) ^ π.boxes.card * ((2 : ℝ) ^ π.boxes.card *
            ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ)) := by gcongr
      _ = (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ) := by
          rw [← mul_assoc, ← mul_pow]; norm_num
  have hdist₂ := normScaleBox_projBox_distToInt v (1 / w) hwinv q_dir hqpos (hqdist none)
  refine ⟨t, ht, fun k ↦ ?_, fun B hB ↦ ?_⟩
  · calc (boxScale t ht C).upper k - (boxScale t ht C).lower k
        = t * (C.upper k - C.lower k) := by simp [← mul_sub]
      _ ≤ t * w := mul_le_mul_of_nonneg_left (hi_long k) ht.le
      _ = (q_dir : ℝ) := by dsimp [t]; rw [mul_assoc, one_div_mul_cancel hw.ne', mul_one]
      _ ≤ (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (q B i) (q B j) : ℝ) := hq_real
  · have hB₂_mem : T B ∈ π₂.boxes := mem_normScalePrepartition.mpr ⟨B, hB, rfl⟩
    let π_ji := slicePrepartition π₂ hj_ne (T B)
    have hπ_ji : π_ji.IsPartition := isPartition_slicePrepartition hπ₂ hj_ne hB₂_mem
    let f_slice : Box (Fin d) → Box (Fin 2) := fun B' ↦ projBox j i (T B')
    let A_slice : Set (Box (Fin d)) := {B' ∈ π.boxes | T B' ∈ sliceBoxes π₂ j i (T B)}
    have hf_inj : Set.InjOn f_slice A_slice := fun _ h₁ _ h₂ heq ↦
      hT_inj (projBox_injOn_sliceBoxes hj_ne (T B) h₁.2 h₂.2 heq)
    let p_ji : Box (Fin 2) → ℕ := pullOn f_slice A_slice (fun B' ↦ q B' i) 1
    let q_ji : Box (Fin 2) → ℕ := pullOn f_slice A_slice (fun B' ↦ q B' j) 1
    have hK_mem : ∀ K ∈ π_ji.boxes, ∃ B' ∈ A_slice, f_slice B' = K := by
      intro K hK
      rcases (mem_slicePrepartition hj_ne).mp hK with ⟨B₂', hB₂', rfl⟩
      rcases mem_normScalePrepartition.mp (Finset.mem_filter.mp hB₂').1 with ⟨B', hB', rfl⟩
      exact ⟨B', ⟨hB', hB₂'⟩, rfl⟩
    have hp_apply : ∀ {B'}, B' ∈ A_slice → p_ji (f_slice B') = q B' i := fun h ↦
      pullOn_apply hf_inj (fun B' ↦ q B' i) 1 h
    have hq_apply : ∀ {B'}, B' ∈ A_slice → q_ji (f_slice B') = q B' j := fun h ↦
      pullOn_apply hf_inj (fun B' ↦ q B' j) 1 h
    have hp_ji : ∀ K ∈ π_ji.boxes, 0 < p_ji K := fun K hK ↦ by
      rcases hK_mem K hK with ⟨B', hB', rfl⟩; rw [hp_apply hB']; exact hq_pos B' hB'.1 i
    have hq_ji : ∀ K ∈ π_ji.boxes, 0 < q_ji K := fun K hK ↦ by
      rcases hK_mem K hK with ⟨B', hB', rfl⟩; rw [hq_apply hB']; exact hq_pos B' hB'.1 j
    have hratio_ji : ∀ K ∈ π_ji.boxes, HasAspectRatio K (p_ji K) (q_ji K) := fun K hK ↦ by
      rcases hK_mem K hK with ⟨B', hB', rfl⟩
      rw [hp_apply hB', hq_apply hB', hasAspectRatio_def]
      obtain ⟨c, _, hc⟩ := (isSimilarTo_def B' (q B')).mp (hsim B' hB'.1)
      simp only [f_slice, projBox_upper_one, projBox_lower_one, projBox_upper_zero,
        projBox_lower_zero, T, normScaleBox_side, hc i, hc j]
      ring
    have hy_ji : ∃ a b : ℤ, (projBox j i C₂).lower 1 = a ∧ (projBox j i C₂).upper 1 = b :=
      ⟨0, (q_dir : ℤ),
        by rw [projBox_lower_one, Int.cast_zero]; exact normScaleBox_ambient_lower _ _ _ _ C i,
        by
          rw [projBox_upper_one, Int.cast_natCast]
          exact normScaleBox_ambient_upper_unit (q_dir : ℝ) hqpos C i⟩
    have hc_ji : ∀ K ∈ π_ji.boxes,
        Real.distToInt ((K.upper 1 - K.lower 1) / (p_ji K : ℝ)) ≤
          1 / (2 * (max (p_ji K) (q_ji K) : ℝ)) := fun K hK ↦ by
      rcases hK_mem K hK with ⟨B', hB', rfl⟩
      rw [hp_apply hB', hq_apply hB']
      have hside : ((f_slice B').upper 1 - (f_slice B').lower 1) / (q B' i : ℝ) =
          (q_dir : ℝ) * (((B₁Of B').upper i - (B₁Of B').lower i) / (q B' i : ℝ)) := by
        simp only [f_slice, projBox_upper_one, projBox_lower_one, T, B₁Of, normScaleBox_side,
          one_mul]
        ring
      rw [hside]
      have hlt := hqdist (some ⟨B', hB'.1⟩) _ (Finset.mem_singleton_self _)
      have hm_cast : (m (some ⟨B', hB'.1⟩) : ℝ) = 2 * (max (q B' i) (q B' j) : ℝ) := by
        simp [m]
      rw [hm_cast] at hlt; exact hlt.le
    have hdist_ji : ∀ K ∈ π_ji.boxes, ∀ idx : Fin 2,
        Real.distToInt (K.lower idx) < 1 / 4 ∧ Real.distToInt (K.upper idx) < 1 / 4 := by
      intro K hK idx
      rcases hK_mem K hK with ⟨B', hB', rfl⟩
      exact hdist₂ B' hB'.1 idx
    have hB_slice : B ∈ A_slice := ⟨hB, self_mem_sliceBoxes j i hB₂_mem⟩
    have hfB_mem : f_slice B ∈ π_ji.boxes :=
      (mem_slicePrepartition hj_ne).mpr ⟨T B, self_mem_sliceBoxes j i hB₂_mem, rfl⟩
    obtain ⟨s, hs_pos, hs1, _⟩ := rectangle_tiling_integer_multiples_of_distToInt
      hπ_ji p_ji q_ji hp_ji hq_ji hratio_ji hy_ji hc_ji hdist_ji (f_slice B) hfB_mem
    rw [hp_apply hB_slice] at hs1
    obtain ⟨c, _, hc⟩ := (isSimilarTo_def B (q B)).mp (hsim B hB)
    have h1 : (f_slice B).upper 1 - (f_slice B).lower 1 = t * (B.upper i - B.lower i) := by
      dsimp only [f_slice, projBox_upper_one, projBox_lower_one, T]
      rw [normScaleBox_side]
    have hi_eq : (t * c) * (q B i : ℝ) = (s : ℝ) * (q B i : ℝ) := by
      have h2 : ((s * q B i : ℕ) : ℝ) = (s : ℝ) * (q B i : ℝ) := by push_cast; rfl
      rw [h1, hc i] at hs1
      linarith [hs1, h2]
    have htc : t * c = (s : ℝ) :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr (hq_pos B hB i).ne') hi_eq
    refine ⟨s, hs_pos, fun k ↦ ?_⟩
    calc (boxScale t ht B).upper k - (boxScale t ht B).lower k
        = t * (B.upper k - B.lower k) := by simp [← mul_sub]
      _ = (t * c) * (q B k : ℝ) := by rw [hc k]; ring
      _ = (s : ℝ) * (q B k : ℝ) := by rw [htc]
      _ = ((s * q B k : ℕ) : ℝ) := by push_cast; rfl

/-- Theorems `intro_scaleqrect` and `scaleqrect` (`main.tex:243-252, 1191-1218`): any tiling of a
rectangle `R : Box (Fin 2)` by `n` rectangles with vertical-to-horizontal side ratios `p B / q B`
(`p B, q B > 0`) admits a positive scaling with longest side length at most
`8 ^ n * ∏ B ∈ π.boxes, max (p B) (q B)` such that the side lengths of every tile `B` are
positive integer multiples of `(p B, q B)`. -/
theorem rectangle_tiling_similar_rescale_integer_sides {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (p q : Box (Fin 2) → ℕ)
    (hp : ∀ B ∈ π.boxes, 0 < p B) (hq : ∀ B ∈ π.boxes, 0 < q B)
    (hratio : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B)) :
    ∃ t : ℝ, ∃ ht : 0 < t,
      max ((boxScale t ht R).upper 0 - (boxScale t ht R).lower 0)
        ((boxScale t ht R).upper 1 - (boxScale t ht R).lower 1) ≤
        (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (p B) (q B) : ℝ) ∧
      ∀ B ∈ π.boxes, ∃ s : ℕ, 0 < s ∧
        (boxScale t ht B).upper 1 - (boxScale t ht B).lower 1 = ((s * p B : ℕ) : ℝ) ∧
        (boxScale t ht B).upper 0 - (boxScale t ht B).lower 0 = ((s * q B : ℕ) : ℝ) := by
  let qvec : Box (Fin 2) → Fin 2 → ℕ := fun B k ↦ if k = 0 then q B else p B
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hqvec_pos : ∀ B ∈ π.boxes, ∀ k : Fin 2, 0 < qvec B k := fun B hB k ↦ by
    fin_cases k <;> simp only [qvec] <;> first | exact hq B hB | exact hp B hB
  have hsim : ∀ B ∈ π.boxes, IsSimilarTo B (qvec B) := fun B hB ↦
    (isSimilarTo_def B (qvec B)).mpr ⟨(B.upper 1 - B.lower 1) / (p B : ℝ),
      div_pos (sub_pos.mpr (B.lower_lt_upper 1)) (Nat.cast_pos.mpr (hp B hB)), fun k ↦ by
        have hp_ne : (p B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp B hB).ne'
        by_cases hk : k = 0
        · subst hk
          simp only [qvec, ↓reduceIte]
          rw [div_mul_eq_mul_div, mul_comm (B.upper 1 - B.lower 1),
            (hasAspectRatio_def B (p B) (q B)).mp (hratio B hB), mul_div_cancel_left₀ _ hp_ne]
        · have hk1 : k = 1 := by omega
          subst hk1
          simp only [qvec, h10, ↓reduceIte]
          rw [div_mul_cancel₀ _ hp_ne]⟩
  have hfrom : ∀ (i j : Fin 2), j ≠ i →
      (∀ k : Fin 2, R.upper k - R.lower k ≤ R.upper i - R.lower i) →
      ∃ t : ℝ, ∃ ht : 0 < t,
        max ((boxScale t ht R).upper 0 - (boxScale t ht R).lower 0)
          ((boxScale t ht R).upper 1 - (boxScale t ht R).lower 1) ≤
          (8 : ℝ) ^ π.boxes.card * ∏ B ∈ π.boxes, (max (p B) (q B) : ℝ) ∧
        ∀ B ∈ π.boxes, ∃ s : ℕ, 0 < s ∧
          (boxScale t ht B).upper 1 - (boxScale t ht B).lower 1 = ((s * p B : ℕ) : ℝ) ∧
          (boxScale t ht B).upper 0 - (boxScale t ht B).lower 0 = ((s * q B : ℕ) : ℝ) := by
    intro i j hij hilong
    obtain ⟨t, ht, hbound, htiles⟩ :=
      hypercuboid_similar_tiling_rescale le_rfl hπ qvec hqvec_pos hsim i hilong j hij
    have hprod : ∏ B ∈ π.boxes, (max (qvec B i) (qvec B j) : ℝ) =
        ∏ B ∈ π.boxes, (max (p B) (q B) : ℝ) := Finset.prod_congr rfl fun B _ ↦ by
      rcases (by omega : (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [qvec, h10]
      · simp [qvec, h10, max_comm]
    rw [hprod] at hbound
    refine ⟨t, ht, max_le (hbound 0) (hbound 1), fun B hB ↦ ?_⟩
    obtain ⟨s, hs_pos, hs⟩ := htiles B hB
    exact ⟨s, hs_pos, by simpa [qvec, h10] using hs 1, by simpa [qvec] using hs 0⟩
  by_cases hle : R.upper 0 - R.lower 0 ≤ R.upper 1 - R.lower 1
  · exact hfrom 1 0 (by decide)
      (fun k ↦ by fin_cases k <;> first | exact hle | exact le_rfl)
  · exact hfrom 0 1 (by decide)
      (fun k ↦ by fin_cases k <;> first | exact le_rfl | exact le_of_not_ge hle)

end

end Papers.arxiv_2201_11545
