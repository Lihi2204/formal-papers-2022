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

public import Papers.arxiv_2201_11545.GridAndDirichlet
public import Papers.arxiv_2201_11545.BoxTilingAPI
import Mathlib.Tactic

/-!
# Max Dehn's Theorem via Diophantine Approximation

Formalization of `Observation obs`, `Observation keylemma`, and `Theorem maxdehntheorem`
(Max Dehn's Theorem) from Section 2 (`main.tex:99-103, 587-652`) of `arXiv:2201.11545`,
together with the shared sorted-grid interval-telescoping helper `sum_sub_eq_sum_of_iUnion_Ioc_eq`.
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Sorted-Grid Interval Telescoping and Fiber Partitioning -/

private theorem pairwise_lt_of_pairwise_le_nodup {L : List ℝ}
    (hle : L.Pairwise (· ≤ ·)) (hn : L.Nodup) : L.Pairwise (· < ·) := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hn
    refine ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) (fun hab ↦ hn.1 (hab ▸ hb)),
      ih hle.2 hn.2⟩

private theorem sum_sub_eq_sum_pairs_of_pairwise {f : ℝ → ℝ} :
    ∀ {L : List ℝ}, L.Pairwise (· < ·) → ∀ {l u : ℝ}, l ∈ L → u ∈ L → l < u →
      f u - f l = ((L.zip L.tail).map fun p ↦
        if p.2 ∈ Set.Ioc l u then f p.2 - f p.1 else 0).sum
  | [], _, _, _, hl, _, _ => absurd hl List.not_mem_nil
  | [_], _, _, _, hl, hu, hlu => by
    simp only [List.mem_singleton] at hl hu
    linarith
  | a :: b :: t, hpair, l, u, hl, hu, hlu => by
    have hcons := List.pairwise_cons.mp hpair
    have hab : a < b := hcons.1 b (by simp)
    have htail : (b :: t).Pairwise (· < ·) := hcons.2
    have htail_rel : ∀ z ∈ t, b < z := (List.pairwise_cons.mp htail).1
    have hu_mem : u ∈ b :: t := by
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hl with rfl | hl'
        · exact absurd hlu (lt_irrefl _)
        · exact absurd (hcons.1 l hl') (not_lt.mpr hlu.le)
      · exact hu'
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hl with rfl | hl'
    · have hbu : b ≤ u := by
        rcases List.mem_cons.mp hu_mem with rfl | hu'
        · exact le_rfl
        · exact (htail_rel u hu').le
      have hb_in : b ∈ Set.Ioc l u := ⟨hab, hbu⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hb_in h)]
      rcases eq_or_lt_of_le hbu with rfl | hbu_lt
      · have hzero : (((b :: t).zip t).map fun p ↦
            if p.2 ∈ Set.Ioc l b then f p.2 - f p.1 else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨p, hp, rfl⟩
          have hgt : b < p.2 := htail_rel p.2 (List.of_mem_zip hp).2
          exact ite_eq_right_iff.mpr (fun hm ↦ absurd hgt (not_lt.mpr hm.2))
        change f b - f l = f b - f l +
          (((b :: t).zip t).map fun p ↦ if p.2 ∈ Set.Ioc l b then f p.2 - f p.1 else 0).sum
        rw [hzero, add_zero]
      · have hIH := sum_sub_eq_sum_pairs_of_pairwise (f := f) htail
          (by simp) hu_mem hbu_lt
        have hcongr : (((b :: t).zip t).map fun p ↦
              if p.2 ∈ Set.Ioc l u then f p.2 - f p.1 else 0) =
            ((b :: t).zip t).map fun p ↦
              if p.2 ∈ Set.Ioc b u then f p.2 - f p.1 else 0 := by
          refine List.map_congr_left fun p hp ↦ ?_
          have hgt : b < p.2 := htail_rel p.2 (List.of_mem_zip hp).2
          simp only [Set.mem_Ioc, hgt, true_and, hab.trans hgt]
        change f u - f l = (f b - f l) + (((b :: t).zip t).map fun p ↦
          if p.2 ∈ Set.Ioc l u then f p.2 - f p.1 else 0).sum
        rw [hcongr]
        change f u - f l = (f b - f l) + (((b :: t).zip (b :: t).tail).map fun p ↦
          if p.2 ∈ Set.Ioc b u then f p.2 - f p.1 else 0).sum
        rw [← hIH]
        ring
    · have hbl : b ≤ l := by
        rcases List.mem_cons.mp hl' with rfl | hl''
        · exact le_rfl
        · exact (htail_rel l hl'').le
      have hb_not : b ∉ Set.Ioc l u := fun hm ↦ not_lt.mpr hbl hm.1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hb_not), zero_add]
      exact sum_sub_eq_sum_pairs_of_pairwise htail hl' hu_mem hlu

private theorem sum_list_map_swap {α : Type*} (s : Finset α) (M : List (ℝ × ℝ))
    (g : α → ℝ × ℝ → ℝ) :
    ∑ a ∈ s, (M.map (g a)).sum = (M.map fun p ↦ ∑ a ∈ s, g a p).sum := by
  induction M with
  | nil => simp
  | cons p M ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem sum_sub_eq_iUnion_sum {α : Type*}
    {L : List ℝ} (hL : L.Pairwise (· < ·)) {s : Finset α} {l u : α → ℝ}
    [DecidablePred (· ∈ ⋃ a ∈ s, Set.Ioc (l a) (u a))]
    (hl_mem : ∀ a ∈ s, l a ∈ L) (hu_mem : ∀ a ∈ s, u a ∈ L)
    (h : ∀ a ∈ s, l a < u a)
    (hd : Set.Pairwise (s : Set α) (Function.onFun Disjoint fun a ↦ Set.Ioc (l a) (u a)))
    (f : ℝ → ℝ) :
    ∑ a ∈ s, (f (u a) - f (l a)) = ((L.zip L.tail).map fun p ↦
      if p.2 ∈ ⋃ a ∈ s, Set.Ioc (l a) (u a) then f p.2 - f p.1 else 0).sum := by
  classical
  calc ∑ a ∈ s, (f (u a) - f (l a))
      = ∑ a ∈ s, ((L.zip L.tail).map fun p ↦
          if p.2 ∈ Set.Ioc (l a) (u a) then f p.2 - f p.1 else 0).sum := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        exact sum_sub_eq_sum_pairs_of_pairwise hL (hl_mem a ha) (hu_mem a ha) (h a ha)
    _ = ((L.zip L.tail).map fun p ↦ ∑ a ∈ s,
          if p.2 ∈ Set.Ioc (l a) (u a) then f p.2 - f p.1 else 0).sum :=
        sum_list_map_swap s (L.zip L.tail)
          (fun a p ↦ if p.2 ∈ Set.Ioc (l a) (u a) then f p.2 - f p.1 else 0)
    _ = ((L.zip L.tail).map fun p ↦
          if p.2 ∈ ⋃ a ∈ s, Set.Ioc (l a) (u a) then f p.2 - f p.1 else 0).sum := by
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        by_cases hm : p.2 ∈ ⋃ a ∈ s, Set.Ioc (l a) (u a)
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]
          rcases Set.mem_iUnion₂.mp hm with ⟨a₀, ha₀, hp₀⟩
          rw [Finset.sum_eq_single a₀
            (fun a ha hne ↦ ite_eq_right_iff.mpr (fun hp ↦
              absurd hp₀ (Set.disjoint_left.mp (hd ha ha₀ hne) hp)))
            (fun hnot ↦ absurd ha₀ hnot)]
          exact ite_eq_left_iff.mpr (fun hn ↦ absurd hp₀ hn)
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm)]
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          exact ite_eq_right_iff.mpr (fun hp ↦ absurd (Set.mem_iUnion₂.mpr ⟨a, ha, hp⟩) hm)

theorem sum_sub_eq_sum_of_iUnion_Ioc_eq {α β : Type*}
    {s : Finset α} {t : Finset β} {l₁ u₁ : α → ℝ} {l₂ u₂ : β → ℝ}
    (h₁ : ∀ a ∈ s, l₁ a < u₁ a) (h₂ : ∀ b ∈ t, l₂ b < u₂ b)
    (hd₁ : Set.Pairwise (s : Set α) (Function.onFun Disjoint fun a ↦ Set.Ioc (l₁ a) (u₁ a)))
    (hd₂ : Set.Pairwise (t : Set β) (Function.onFun Disjoint fun b ↦ Set.Ioc (l₂ b) (u₂ b)))
    (heq : (⋃ a ∈ s, Set.Ioc (l₁ a) (u₁ a)) = ⋃ b ∈ t, Set.Ioc (l₂ b) (u₂ b))
    (f : ℝ → ℝ) :
    ∑ a ∈ s, (f (u₁ a) - f (l₁ a)) = ∑ b ∈ t, (f (u₂ b) - f (l₂ b)) := by
  classical
  let X : Finset ℝ := s.image l₁ ∪ s.image u₁ ∪ t.image l₂ ∪ t.image u₂
  let L : List ℝ := X.sort (· ≤ ·)
  have hL : L.Pairwise (· < ·) :=
    pairwise_lt_of_pairwise_le_nodup (X.pairwise_sort (· ≤ ·)) (X.sort_nodup (· ≤ ·))
  have hl₁ : ∀ a ∈ s, l₁ a ∈ L := fun a ha ↦ (Finset.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem l₁ ha))))
  have hu₁ : ∀ a ∈ s, u₁ a ∈ L := fun a ha ↦ (Finset.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem u₁ ha))))
  have hl₂ : ∀ b ∈ t, l₂ b ∈ L := fun b hb ↦ (Finset.mem_sort _).mpr
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem l₂ hb)))
  have hu₂ : ∀ b ∈ t, u₂ b ∈ L := fun b hb ↦ (Finset.mem_sort _).mpr
    (Finset.mem_union_right _ (Finset.mem_image_of_mem u₂ hb))
  rw [sum_sub_eq_iUnion_sum hL hl₁ hu₁ h₁ hd₁ f, sum_sub_eq_iUnion_sum hL hl₂ hu₂ h₂ hd₂ f, heq]

/-! ### Max Dehn's Theorem via Half-Shifted Grid Counting -/

theorem vec_mem_box_iff {B : Box (Fin 2)} {x y : ℝ} :
    ![x, y] ∈ B ↔ x ∈ Set.Ioc (B.lower 0) (B.upper 0) ∧ y ∈ Set.Ioc (B.lower 1) (B.upper 1) :=
  ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simpa⟩

theorem fract_ne_half_of_hnovtx {R : Box (Fin 2)} {π : Prepartition R}
    (hnovtx : ∀ B ∈ π.boxes, ∀ k : ℤ, ∀ x y : ℝ,
      (x = B.lower 0 ∨ x = B.upper 0) → (y = B.lower 1 ∨ y = B.upper 1) →
      ![x, y] ∉ halfShiftedVerticalLine k ∧ ![x, y] ∉ halfShiftedHorizontalLine k)
    {B : Box (Fin 2)} (hB : B ∈ π.boxes) (i : Fin 2) :
    Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2 := by
  fin_cases i
  · exact ⟨fract_ne_half_iff_forall_ne_add_half.mpr fun k hk ↦
      (hnovtx B hB k (B.lower 0) (B.lower 1) (Or.inl rfl) (Or.inl rfl)).1
        (mem_halfShiftedVerticalLine.mpr hk),
      fract_ne_half_iff_forall_ne_add_half.mpr fun k hk ↦
      (hnovtx B hB k (B.upper 0) (B.lower 1) (Or.inr rfl) (Or.inl rfl)).1
        (mem_halfShiftedVerticalLine.mpr hk)⟩
  · exact ⟨fract_ne_half_iff_forall_ne_add_half.mpr fun k hk ↦
      (hnovtx B hB k (B.lower 0) (B.lower 1) (Or.inl rfl) (Or.inl rfl)).2
        (mem_halfShiftedHorizontalLine.mpr hk),
      fract_ne_half_iff_forall_ne_add_half.mpr fun k hk ↦
      (hnovtx B hB k (B.lower 0) (B.upper 1) (Or.inl rfl) (Or.inr rfl)).2
        (mem_halfShiftedHorizontalLine.mpr hk)⟩

theorem hnovtx_of_hdist {R : Box (Fin 2)} {π : Prepartition R}
    (hdist : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Real.distToInt (B.lower i) < 1 / 4 ∧ Real.distToInt (B.upper i) < 1 / 4) :
    ∀ B ∈ π.boxes, ∀ k : ℤ, ∀ x y : ℝ,
      (x = B.lower 0 ∨ x = B.upper 0) → (y = B.lower 1 ∨ y = B.upper 1) →
      ![x, y] ∉ halfShiftedVerticalLine k ∧ ![x, y] ∉ halfShiftedHorizontalLine k := by
  intro B hB k x y hx hy
  have hd0 := hdist B hB 0
  have hd1 := hdist B hB 1
  have hfx : Int.fract x ≠ 1 / 2 := by
    rcases hx with rfl | rfl
    · exact fract_ne_half_of_distToInt_lt_half (by linarith [hd0.1])
    · exact fract_ne_half_of_distToInt_lt_half (by linarith [hd0.2])
  have hfy : Int.fract y ≠ 1 / 2 := by
    rcases hy with rfl | rfl
    · exact fract_ne_half_of_distToInt_lt_half (by linarith [hd1.1])
    · exact fract_ne_half_of_distToInt_lt_half (by linarith [hd1.2])
  rw [mem_halfShiftedVerticalLine, mem_halfShiftedHorizontalLine]
  exact ⟨fract_ne_half_iff_forall_ne_add_half.mp hfx k,
    fract_ne_half_iff_forall_ne_add_half.mp hfy k⟩

private theorem ambient_fract_ne_half {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition)
    (hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2)
    (i : Fin 2) :
    Int.fract (R.lower i) ≠ 1 / 2 ∧ Int.fract (R.upper i) ≠ 1 / 2 := by
  constructor
  · have hcov := (prepartition_isPartition_iff_closed_tiling π).mp hπ
    have hlow : R.lower ∈ Box.Icc R := R.lower_mem_Icc
    rw [← hcov, Set.mem_iUnion₂] at hlow
    rcases hlow with ⟨B, hB, hmem⟩
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
    rw [le_antisymm (hle.1 i) (hmem.1 i)]
    exact (hnohalf B hB i).1
  · obtain ⟨B, hB, hmem⟩ := hπ R.upper R.upper_mem
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
    rw [le_antisymm (hmem i).2 (hle.2 i)]
    exact (hnohalf B hB i).2

private theorem halfIntOpenCount_eq_Ico_card {a b : ℝ} (ha : Int.fract a ≠ 1 / 2)
    (hb : Int.fract b ≠ 1 / 2) :
    halfIntOpenCount a b = (Finset.Ico (round a) (round b)).card := by
  rw [halfIntOpenCount_def, halfIntOpenSet_eq_Ico ha hb, Set.ncard_coe_finset]

private theorem halfIntOpenCount_mul_side_eq_sum {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition)
    (hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2)
    (i : Fin 2) :
    (halfIntOpenCount (R.lower i) (R.upper i) : ℝ) * (R.upper (Fin.rev i) - R.lower (Fin.rev i)) =
      ∑ B ∈ π.boxes,
        (halfIntOpenCount (B.lower i) (B.upper i) : ℝ) *
          (B.upper (Fin.rev i) - B.lower (Fin.rev i)) := by
  classical
  let j : Fin 2 := Fin.rev i
  have hji : j ≠ i := by fin_cases i <;> decide
  have hR_nh := ambient_fract_ne_half hπ hnohalf i
  let SR : Finset ℤ := Finset.Ico (round (R.lower i)) (round (R.upper i))
  let SB : Box (Fin 2) → Finset ℤ := fun B ↦ Finset.Ico (round (B.lower i)) (round (B.upper i))
  have hSB_sub : ∀ B ∈ π.boxes, SB B ⊆ SR := by
    intro B hB k hk
    have hB_nh := hnohalf B hB i
    have hmem : k ∈ halfIntOpenSet (B.lower i) (B.upper i) := by
      rw [halfIntOpenSet_eq_Ico hB_nh.1 hB_nh.2, Finset.mem_coe]
      exact hk
    rw [mem_halfIntOpenSet] at hmem
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
    have hRmem : k ∈ halfIntOpenSet (R.lower i) (R.upper i) := by
      rw [mem_halfIntOpenSet]
      exact ⟨lt_of_le_of_lt (hle.1 i) hmem.1, lt_of_lt_of_le hmem.2 (hle.2 i)⟩
    rw [halfIntOpenSet_eq_Ico hR_nh.1 hR_nh.2, Finset.mem_coe] at hRmem
    exact hRmem
  have hslice : ∀ k ∈ SR,
      R.upper j - R.lower j =
        ∑ B ∈ π.boxes.filter (fun B ↦ k ∈ SB B), (B.upper j - B.lower j) := by
    intro k hk
    let x : ℝ := (k : ℝ) + 1 / 2
    have hxR : x ∈ Set.Ioo (R.lower i) (R.upper i) := by
      have hk' : k ∈ halfIntOpenSet (R.lower i) (R.upper i) := by
        rw [halfIntOpenSet_eq_Ico hR_nh.1 hR_nh.2, Finset.mem_coe]
        exact hk
      exact mem_halfIntOpenSet.mp hk'
    let pt : ℝ → Fin 2 → ℝ := fun y idx ↦ if idx = i then x else y
    have mem_pt : ∀ (B : Box (Fin 2)) (y : ℝ),
        pt y ∈ B ↔ x ∈ Set.Ioc (B.lower i) (B.upper i) ∧ y ∈ Set.Ioc (B.lower j) (B.upper j) := by
      intro B y
      constructor
      · intro h
        exact ⟨by simpa [pt] using h i, by simpa [pt, hji] using h j⟩
      · rintro ⟨hx, hy⟩ idx
        by_cases hidx : idx = i
        · subst hidx; simpa [pt] using hx
        · have hj : idx = j := by fin_cases i <;> fin_cases idx <;> simp_all [j]
          subst hj; simpa [pt, hji] using hy
    let sk := π.boxes.filter (fun B ↦ k ∈ SB B)
    have hmem_sk : ∀ B ∈ π.boxes, (B ∈ sk ↔ x ∈ Set.Ioo (B.lower i) (B.upper i)) := by
      intro B hB
      have hB_nh := hnohalf B hB i
      simp only [sk, Finset.mem_filter, hB, true_and]
      have : k ∈ SB B ↔ k ∈ halfIntOpenSet (B.lower i) (B.upper i) := by
        rw [halfIntOpenSet_eq_Ico hB_nh.1 hB_nh.2, Finset.mem_coe]
      rw [this, mem_halfIntOpenSet]
      rfl
    have hdisj_sk : Set.Pairwise (sk : Set (Box (Fin 2)))
        (Function.onFun Disjoint fun B ↦ Set.Ioc (B.lower j) (B.upper j)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy₁ hy₂
      have hB₁_m : B₁ ∈ π.boxes := (Finset.mem_filter.mp hB₁).1
      have hB₂_m : B₂ ∈ π.boxes := (Finset.mem_filter.mp hB₂).1
      have hp₁ : pt y ∈ B₁ :=
        (mem_pt B₁ y).mpr ⟨Set.Ioo_subset_Ioc_self ((hmem_sk B₁ hB₁_m).mp hB₁), hy₁⟩
      have hp₂ : pt y ∈ B₂ :=
        (mem_pt B₂ y).mpr ⟨Set.Ioo_subset_Ioc_self ((hmem_sk B₂ hB₂_m).mp hB₂), hy₂⟩
      exact hne (π.eq_of_mem_of_mem hB₁_m hB₂_m hp₁ hp₂)
    have hunion : (⋃ _ ∈ ({()} : Finset Unit), Set.Ioc (R.lower j) (R.upper j)) =
        ⋃ B ∈ sk, Set.Ioc (B.lower j) (B.upper j) := by
      ext y
      simp only [Finset.mem_singleton, Set.mem_iUnion₂]
      constructor
      · rintro ⟨_, -, hy⟩
        obtain ⟨B, hB, hptB⟩ := hπ (pt y) ((mem_pt R y).mpr ⟨Set.Ioo_subset_Ioc_self hxR, hy⟩)
        obtain ⟨hxB_ioc, hyB⟩ := (mem_pt B y).mp hptB
        have hxB_ne : x ≠ B.upper i :=
          (fract_ne_half_iff_forall_ne_add_half.mp (hnohalf B hB i).2 k).symm
        exact ⟨B, (hmem_sk B hB).mpr ⟨hxB_ioc.1, lt_of_le_of_ne hxB_ioc.2 hxB_ne⟩, hyB⟩
      · rintro ⟨B, hB, hy⟩
        have hle := Box.le_iff_bounds.mp (π.le_of_mem (Finset.mem_filter.mp hB).1)
        exact ⟨(), trivial, Set.Ioc_subset_Ioc (hle.1 j) (hle.2 j) hy⟩
    have hsum := sum_sub_eq_sum_of_iUnion_Ioc_eq
      (s := ({()} : Finset Unit)) (t := sk)
      (l₁ := fun _ ↦ R.lower j) (u₁ := fun _ ↦ R.upper j)
      (l₂ := fun B ↦ B.lower j) (u₂ := fun B ↦ B.upper j)
      (fun _ _ ↦ R.lower_lt_upper j) (fun B _ ↦ B.lower_lt_upper j)
      (by simp) hdisj_sk hunion id
    simpa [id] using hsum
  calc (halfIntOpenCount (R.lower i) (R.upper i) : ℝ) * (R.upper j - R.lower j)
      = (SR.card : ℝ) * (R.upper j - R.lower j) := by
          rw [halfIntOpenCount_eq_Ico_card hR_nh.1 hR_nh.2]
    _ = ∑ _k ∈ SR, (R.upper j - R.lower j) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ k ∈ SR, ∑ B ∈ π.boxes.filter (fun B ↦ k ∈ SB B), (B.upper j - B.lower j) :=
          Finset.sum_congr rfl hslice
    _ = ∑ k ∈ SR, ∑ B ∈ π.boxes, if k ∈ SB B then B.upper j - B.lower j else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_filter]
    _ = ∑ B ∈ π.boxes, ∑ k ∈ SR, if k ∈ SB B then B.upper j - B.lower j else 0 := Finset.sum_comm
    _ = ∑ B ∈ π.boxes, (halfIntOpenCount (B.lower i) (B.upper i) : ℝ) *
          (B.upper j - B.lower j) := by
          refine Finset.sum_congr rfl fun B hB ↦ ?_
          have hB_nh := hnohalf B hB i
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            halfIntOpenCount_eq_Ico_card hB_nh.1 hB_nh.2]
          congr 2
          have hfeq : SR.filter (· ∈ SB B) = SR ∩ SB B := Finset.filter_mem_eq_inter
          rw [hfeq, Finset.inter_eq_right.mpr (hSB_sub B hB)]

/-- Observation `obs` (`main.tex:587-616`): if a rectangle `R` is partitioned into squares such
that at least one `1/2`-shifted vertical grid line meets `R`, no vertex of any square lies on any
`1/2`-shifted grid line, and each square meets equal numbers of `1/2`-shifted vertical and
horizontal grid lines, then the aspect ratio of `R` is rational. -/
theorem dehn_aspect_ratio_of_halfGrid {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (hsq : ∀ B ∈ π.boxes, IsSquare B)
    (hvert : ∃ k : ℤ, ∃ p ∈ Box.Icc R, p ∈ halfShiftedVerticalLine k)
    (hnovtx : ∀ B ∈ π.boxes, ∀ k : ℤ, ∀ x y : ℝ,
      (x = B.lower 0 ∨ x = B.upper 0) → (y = B.lower 1 ∨ y = B.upper 1) →
      ![x, y] ∉ halfShiftedVerticalLine k ∧ ![x, y] ∉ halfShiftedHorizontalLine k)
    (hequal : ∀ B ∈ π.boxes,
      halfIntOpenCount (B.lower 0) (B.upper 0) = halfIntOpenCount (B.lower 1) (B.upper 1)) :
    ∃ q : ℚ, (R.upper 1 - R.lower 1) / (R.upper 0 - R.lower 0) = (q : ℝ) := by
  have hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2 :=
    fun B hB i ↦ fract_ne_half_of_hnovtx hnovtx hB i
  have hR_nh := ambient_fract_ne_half hπ hnohalf 0
  have hv_pos : 0 < halfIntOpenCount (R.lower 0) (R.upper 0) := by
    rcases hvert with ⟨k, p, hpR, hpk⟩
    rw [mem_halfShiftedVerticalLine] at hpk
    have hlow : R.lower 0 < (k : ℝ) + 1 / 2 := lt_of_le_of_ne (hpk ▸ hpR.1 0)
      (fract_ne_half_iff_forall_ne_add_half.mp hR_nh.1 k)
    have hupp : (k : ℝ) + 1 / 2 < R.upper 0 := lt_of_le_of_ne (hpk ▸ hpR.2 0)
      (fract_ne_half_iff_forall_ne_add_half.mp hR_nh.2 k).symm
    have hmem : k ∈ halfIntOpenSet (R.lower 0) (R.upper 0) :=
      mem_halfIntOpenSet.mpr ⟨hlow, hupp⟩
    have hfin : (halfIntOpenSet (R.lower 0) (R.upper 0)).Finite := by
      rw [halfIntOpenSet_eq_Ico hR_nh.1 hR_nh.2]; exact Finset.finite_toSet _
    rw [halfIntOpenCount_def]
    exact (Set.ncard_pos hfin).mpr ⟨k, hmem⟩
  have h0 := halfIntOpenCount_mul_side_eq_sum hπ hnohalf 0
  have h1 := halfIntOpenCount_mul_side_eq_sum hπ hnohalf 1
  have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
  have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
  rw [hr0] at h0
  rw [hr1] at h1
  have hsum_eq :
      ∑ B ∈ π.boxes,
        (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) * (B.upper 1 - B.lower 1) =
      ∑ B ∈ π.boxes,
        (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) * (B.upper 0 - B.lower 0) := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [hequal B hB, (isSquare_def B).mp (hsq B hB)]
  have hprod :
      (halfIntOpenCount (R.lower 0) (R.upper 0) : ℝ) * (R.upper 1 - R.lower 1) =
      (halfIntOpenCount (R.lower 1) (R.upper 1) : ℝ) * (R.upper 0 - R.lower 0) :=
    h0.trans (hsum_eq.trans h1.symm)
  refine ⟨(halfIntOpenCount (R.lower 1) (R.upper 1) : ℚ) /
    (halfIntOpenCount (R.lower 0) (R.upper 0) : ℚ), ?_⟩
  have hv_ne : (halfIntOpenCount (R.lower 0) (R.upper 0) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hv_pos.ne'
  have hw_ne : R.upper 0 - R.lower 0 ≠ 0 := (sub_pos.mpr (R.lower_lt_upper 0)).ne'
  push_cast
  field_simp [hv_ne, hw_ne]
  linarith

/-- Observation `keylemma` (`main.tex:618-641`): if `a₁, a₂, a₃, a₄` each lie within distance
strictly less than `1 / 4` of an integer and `a₂ - a₁ = a₄ - a₃ > 0`, then `(a₁, a₂)` and
`(a₃, a₄)` contain equal numbers of `1/2`-shifted integers. -/
theorem square_halfGrid_count_eq_of_distToInt_lt_quarter {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : Real.distToInt a₁ < 1 / 4) (h₂ : Real.distToInt a₂ < 1 / 4)
    (h₃ : Real.distToInt a₃ < 1 / 4) (h₄ : Real.distToInt a₄ < 1 / 4)
    (hsq : a₂ - a₁ = a₄ - a₃) (hpos : 0 < a₂ - a₁) :
    halfIntOpenCount a₁ a₂ = halfIntOpenCount a₃ a₄ := by
  have hf₁ : Int.fract a₁ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hf₂ : Int.fract a₂ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hf₃ : Int.fract a₃ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hf₄ : Int.fract a₄ ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hc1 := halfIntOpenCount_eq_round_sub (by linarith : a₁ ≤ a₂) hf₁ hf₂
  have hc2 := halfIntOpenCount_eq_round_sub (by linarith : a₃ ≤ a₄) hf₃ hf₄
  have hround := round_sub_eq_of_distToInt_lt_quarter h₁ h₂ h₃ h₄ hsq
  omega

/-- Theorem `maxdehntheorem` (`main.tex:99-103, 643-652`, Max Dehn's Theorem): if a rectangle
`R : Box (Fin 2)` is partitioned into axis-parallel squares, then its aspect ratio
`(R.upper 1 - R.lower 1) / (R.upper 0 - R.lower 0)` is rational. -/
theorem dehn_square_tiling_aspect_rational {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (hsq : ∀ B ∈ π.boxes, IsSquare B) :
    ∃ q : ℚ, (R.upper 1 - R.lower 1) / (R.upper 0 - R.lower 0) = (q : ℝ) := by
  classical
  let v : Fin 2 → ℝ := fun i ↦ -R.lower i
  let R₀ := boxTranslate v R
  let π₀ := prepartitionTranslate v π
  have hπ₀ : π₀.IsPartition := isPartition_prepartitionTranslate v hπ
  let w : ℝ := R.upper 0 - R.lower 0
  have hw : 0 < w := sub_pos.mpr (R.lower_lt_upper 0)
  have hwinv : 0 < 1 / w := one_div_pos.mpr hw
  let R₁ := boxScale (1 / w) hwinv R₀
  let π₁ := prepartitionScale (1 / w) hwinv π₀
  have hπ₁ : π₁.IsPartition := isPartition_prepartitionScale (1 / w) hwinv hπ₀
  let S : Finset ℝ := π₁.boxes.biUnion fun B ↦ {B.lower 0, B.upper 0, B.lower 1, B.upper 1}
  obtain ⟨q, hq1, _, hqdist⟩ := dirichlet_simultaneous S (N := 4) (by norm_num)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  let R₂ := boxScale (q : ℝ) hqpos R₁
  let π₂ := prepartitionScale (q : ℝ) hqpos π₁
  have hπ₂ : π₂.IsPartition := isPartition_prepartitionScale (q : ℝ) hqpos hπ₁
  have hsq₂ : ∀ B ∈ π₂.boxes, IsSquare B := by
    intro B hB
    rw [Prepartition.mem_boxes, mem_prepartitionScale] at hB
    rcases hB with ⟨B₁, hB₁, rfl⟩
    rw [mem_prepartitionScale] at hB₁
    rcases hB₁ with ⟨B₀, hB₀, rfl⟩
    rw [mem_prepartitionTranslate] at hB₀
    rcases hB₀ with ⟨Borig, hBorig, rfl⟩
    rw [← Prepartition.mem_boxes] at hBorig
    have hso := (isSquare_def Borig).mp (hsq Borig hBorig)
    rw [isSquare_def]
    simp only [boxScale_upper, boxScale_lower, boxTranslate_upper, boxTranslate_lower]
    calc (q : ℝ) * (1 / w * (Borig.upper 0 + v 0)) - (q : ℝ) * (1 / w * (Borig.lower 0 + v 0))
        = (q : ℝ) * (1 / w * (Borig.upper 0 - Borig.lower 0)) := by ring
      _ = (q : ℝ) * (1 / w * (Borig.upper 1 - Borig.lower 1)) := by rw [hso]
      _ = (q : ℝ) * (1 / w * (Borig.upper 1 + v 1)) -
            (q : ℝ) * (1 / w * (Borig.lower 1 + v 1)) := by ring
  have hdist₂ : ∀ B ∈ π₂.boxes, ∀ i : Fin 2,
      Real.distToInt (B.lower i) < 1 / 4 ∧ Real.distToInt (B.upper i) < 1 / 4 := by
    intro B hB i
    rw [Prepartition.mem_boxes, mem_prepartitionScale] at hB
    rcases hB with ⟨B₁, hB₁, rfl⟩
    rw [← Prepartition.mem_boxes] at hB₁
    fin_cases i
    · exact ⟨by simpa using hqdist (B₁.lower 0) (Finset.mem_biUnion.mpr ⟨B₁, hB₁, by simp⟩),
        by simpa using hqdist (B₁.upper 0) (Finset.mem_biUnion.mpr ⟨B₁, hB₁, by simp⟩)⟩
    · exact ⟨by simpa using hqdist (B₁.lower 1) (Finset.mem_biUnion.mpr ⟨B₁, hB₁, by simp⟩),
        by simpa using hqdist (B₁.upper 1) (Finset.mem_biUnion.mpr ⟨B₁, hB₁, by simp⟩)⟩
  have hnovtx₂ := hnovtx_of_hdist hdist₂
  have hequal₂ : ∀ B ∈ π₂.boxes,
      halfIntOpenCount (B.lower 0) (B.upper 0) = halfIntOpenCount (B.lower 1) (B.upper 1) := by
    intro B hB
    have hd0 := hdist₂ B hB 0
    have hd1 := hdist₂ B hB 1
    exact square_halfGrid_count_eq_of_distToInt_lt_quarter hd0.1 hd0.2 hd1.1 hd1.2
      ((isSquare_def B).mp (hsq₂ B hB)) (sub_pos.mpr (B.lower_lt_upper 0))
  have hvert₂ : ∃ k : ℤ, ∃ p ∈ Box.Icc R₂, p ∈ halfShiftedVerticalLine k := by
    have hR₂_w : R₂.upper 0 - R₂.lower 0 = (q : ℝ) := by
      dsimp only [R₂, R₁, R₀]
      simp only [boxScale_upper, boxScale_lower, boxTranslate_upper, boxTranslate_lower]
      have hne : R.upper 0 - R.lower 0 ≠ 0 := hw.ne'
      calc (q : ℝ) * (1 / w * (R.upper 0 + v 0)) - (q : ℝ) * (1 / w * (R.lower 0 + v 0))
          = (q : ℝ) * (1 / w * (R.upper 0 - R.lower 0)) := by ring
        _ = (q : ℝ) := by dsimp [w]; field_simp [hne]
    have hge1 : (1 : ℝ) ≤ R₂.upper 0 - R₂.lower 0 := by
      rw [hR₂_w]; exact_mod_cast hq1
    let k : ℤ := ⌈R₂.lower 0 - 1 / 2⌉
    have hk_le : R₂.lower 0 - 1 / 2 ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < R₂.lower 0 - 1 / 2 + 1 := Int.ceil_lt_add_one _
    refine ⟨k, ![((k : ℝ) + 1 / 2), R₂.lower 1], ⟨fun idx ↦ ?_, fun idx ↦ ?_⟩, ?_⟩
    · fin_cases idx <;> dsimp <;> linarith
    · fin_cases idx <;> dsimp
      · linarith
      · exact (R₂.lower_lt_upper 1).le
    · simp [mem_halfShiftedVerticalLine]
  obtain ⟨r, hr⟩ := dehn_aspect_ratio_of_halfGrid hπ₂ hsq₂ hvert₂ hnovtx₂ hequal₂
  refine ⟨r, ?_⟩
  rw [← hr]
  simp only [boxScale_upper, boxScale_lower, boxTranslate_upper, boxTranslate_lower]
  have h1 : (q : ℝ) ≠ 0 := hqpos.ne'
  have h2 : (1 / w) ≠ 0 := hwinv.ne'
  field_simp [h1, h2]
  ring

end

end Papers.arxiv_2201_11545
