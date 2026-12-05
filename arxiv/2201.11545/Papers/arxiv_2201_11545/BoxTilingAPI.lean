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

public import Papers.arxiv_2201_11545.Defs
import Mathlib.Tactic

/-!
# Box and Prepartition Tiling API

Affine transformations (`prepartitionScale`, `prepartitionTranslate`, `prepartitionSwap`) on
`BoxIntegral.Prepartition` and the equivalence between `Prepartition.IsPartition` and closed-box
tilings with pairwise disjoint open interiors.
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

@[simp] theorem boxScale_lower {ι : Type*} (t : ℝ) (ht : 0 < t) (B : Box ι) (i : ι) :
    (boxScale t ht B).lower i = t * B.lower i := rfl

@[simp] theorem boxScale_upper {ι : Type*} (t : ℝ) (ht : 0 < t) (B : Box ι) (i : ι) :
    (boxScale t ht B).upper i = t * B.upper i := rfl

@[simp] theorem boxTranslate_lower {ι : Type*} (v : ι → ℝ) (B : Box ι) (i : ι) :
    (boxTranslate v B).lower i = B.lower i + v i := rfl

@[simp] theorem boxTranslate_upper {ι : Type*} (v : ι → ℝ) (B : Box ι) (i : ι) :
    (boxTranslate v B).upper i = B.upper i + v i := rfl

@[simp] theorem boxSwap_lower (B : Box (Fin 2)) (i : Fin 2) :
    (boxSwap B).lower i = B.lower (Fin.rev i) := rfl

@[simp] theorem boxSwap_upper (B : Box (Fin 2)) (i : Fin 2) :
    (boxSwap B).upper i = B.upper (Fin.rev i) := rfl

private theorem box_eq_of_bounds {ι : Type*} {B₁ B₂ : Box ι}
    (hl : ∀ i, B₁.lower i = B₂.lower i) (hu : ∀ i, B₁.upper i = B₂.upper i) : B₁ = B₂ := by
  cases B₁; cases B₂
  simp only [Box.mk.injEq]
  exact ⟨funext hl, funext hu⟩

theorem boxScale_injective {ι : Type*} (t : ℝ) (ht : 0 < t) :
    Function.Injective (boxScale (ι := ι) t ht) := by
  intro B₁ B₂ h
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)
  · exact mul_left_cancel₀ ht.ne' (congr_arg (fun B : Box ι ↦ B.lower i) h)
  · exact mul_left_cancel₀ ht.ne' (congr_arg (fun B : Box ι ↦ B.upper i) h)

theorem boxTranslate_injective {ι : Type*} (v : ι → ℝ) :
    Function.Injective (boxTranslate v) := by
  intro B₁ B₂ h
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_)
  · exact add_right_cancel (congr_arg (fun B : Box ι ↦ B.lower i) h)
  · exact add_right_cancel (congr_arg (fun B : Box ι ↦ B.upper i) h)

theorem boxSwap_involutive : Function.Involutive boxSwap := by
  intro B
  refine box_eq_of_bounds (fun i ↦ ?_) (fun i ↦ ?_) <;> simp

theorem boxSwap_injective : Function.Injective boxSwap :=
  boxSwap_involutive.injective

/-- Scaling a `BoxIntegral.Prepartition I` by `t > 0`. -/
noncomputable def prepartitionScale {ι : Type*} (t : ℝ) (ht : 0 < t) {I : Box ι}
    (π : Prepartition I) : Prepartition (boxScale t ht I) := by
  classical
  refine ⟨π.boxes.image (boxScale t ht), ?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨J', hJ', rfl⟩
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hJ')
    rw [Box.le_iff_bounds]
    exact ⟨fun i ↦ mul_le_mul_of_nonneg_left (hle.1 i) ht.le,
      fun i ↦ mul_le_mul_of_nonneg_left (hle.2 i) ht.le⟩
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rcases Finset.mem_image.mp hJ₁ with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨K₂, hK₂, rfl⟩
    have hKne : K₁ ≠ K₂ := fun heq ↦ hne (heq ▸ rfl)
    change Disjoint ((boxScale t ht K₁ : Box ι) : Set (ι → ℝ)) (boxScale t ht K₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hy₁ : (fun i ↦ t⁻¹ * x i) ∈ K₁ := by
      intro i
      have hi := hx₁ i
      simp only [boxScale_lower, boxScale_upper, Set.mem_Ioc] at hi
      change t⁻¹ * x i ∈ Set.Ioc (K₁.lower i) (K₁.upper i)
      refine ⟨?_, ?_⟩
      · have h1 := mul_lt_mul_of_pos_left hi.1 (inv_pos.mpr ht)
        rwa [inv_mul_cancel_left₀ ht.ne'] at h1
      · have h2 := mul_le_mul_of_nonneg_left hi.2 (inv_pos.mpr ht).le
        rwa [inv_mul_cancel_left₀ ht.ne'] at h2
    have hy₂ : (fun i ↦ t⁻¹ * x i) ∈ K₂ := by
      intro i
      have hi := hx₂ i
      simp only [boxScale_lower, boxScale_upper, Set.mem_Ioc] at hi
      change t⁻¹ * x i ∈ Set.Ioc (K₂.lower i) (K₂.upper i)
      refine ⟨?_, ?_⟩
      · have h1 := mul_lt_mul_of_pos_left hi.1 (inv_pos.mpr ht)
        rwa [inv_mul_cancel_left₀ ht.ne'] at h1
      · have h2 := mul_le_mul_of_nonneg_left hi.2 (inv_pos.mpr ht).le
        rwa [inv_mul_cancel_left₀ ht.ne'] at h2
    exact Set.disjoint_left.mp (π.disjoint_coe_of_mem hK₁ hK₂ hKne) hy₁ hy₂

/-- Translating a `BoxIntegral.Prepartition I` by `v : ι → ℝ`. -/
noncomputable def prepartitionTranslate {ι : Type*} (v : ι → ℝ) {I : Box ι}
    (π : Prepartition I) : Prepartition (boxTranslate v I) := by
  classical
  refine ⟨π.boxes.image (boxTranslate v), ?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨J', hJ', rfl⟩
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hJ')
    rw [Box.le_iff_bounds]
    exact ⟨fun i ↦ by simp only [boxTranslate_lower]; linarith [hle.1 i],
      fun i ↦ by simp only [boxTranslate_upper]; linarith [hle.2 i]⟩
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rcases Finset.mem_image.mp hJ₁ with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨K₂, hK₂, rfl⟩
    have hKne : K₁ ≠ K₂ := fun heq ↦ hne (heq ▸ rfl)
    change Disjoint ((boxTranslate v K₁ : Box ι) : Set (ι → ℝ)) (boxTranslate v K₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hy₁ : (fun i ↦ x i - v i) ∈ K₁ := by
      intro i
      have hi := hx₁ i
      simp only [boxTranslate_lower, boxTranslate_upper, Set.mem_Ioc] at hi
      exact ⟨by linarith, by linarith⟩
    have hy₂ : (fun i ↦ x i - v i) ∈ K₂ := by
      intro i
      have hi := hx₂ i
      simp only [boxTranslate_lower, boxTranslate_upper, Set.mem_Ioc] at hi
      exact ⟨by linarith, by linarith⟩
    exact Set.disjoint_left.mp (π.disjoint_coe_of_mem hK₁ hK₂ hKne) hy₁ hy₂

/-- Transposing a planar `BoxIntegral.Prepartition I` across the diagonal `x = y`. -/
noncomputable def prepartitionSwap {I : Box (Fin 2)} (π : Prepartition I) :
    Prepartition (boxSwap I) := by
  classical
  refine ⟨π.boxes.image boxSwap, ?_, ?_⟩
  · intro J hJ
    rcases Finset.mem_image.mp hJ with ⟨J', hJ', rfl⟩
    have hle := Box.le_iff_bounds.mp (π.le_of_mem hJ')
    rw [Box.le_iff_bounds]
    exact ⟨fun i ↦ hle.1 (Fin.rev i), fun i ↦ hle.2 (Fin.rev i)⟩
  · intro J₁ hJ₁ J₂ hJ₂ hne
    rcases Finset.mem_image.mp hJ₁ with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.mp hJ₂ with ⟨K₂, hK₂, rfl⟩
    have hKne : K₁ ≠ K₂ := fun heq ↦ hne (heq ▸ rfl)
    change Disjoint ((boxSwap K₁ : Box (Fin 2)) : Set (Fin 2 → ℝ)) (boxSwap K₂)
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hy₁ : (fun i ↦ x (Fin.rev i)) ∈ K₁ := by
      intro i
      simpa using hx₁ (Fin.rev i)
    have hy₂ : (fun i ↦ x (Fin.rev i)) ∈ K₂ := by
      intro i
      simpa using hx₂ (Fin.rev i)
    exact Set.disjoint_left.mp (π.disjoint_coe_of_mem hK₁ hK₂ hKne) hy₁ hy₂

theorem mem_prepartitionScale {ι : Type*} {t : ℝ} {ht : 0 < t} {I : Box ι} {π : Prepartition I}
    {J : Box ι} : J ∈ prepartitionScale t ht π ↔ ∃ K ∈ π, boxScale t ht K = J := by
  classical
  rw [← Prepartition.mem_boxes]
  simp [prepartitionScale]

theorem mem_prepartitionTranslate {ι : Type*} {v : ι → ℝ} {I : Box ι} {π : Prepartition I}
    {J : Box ι} : J ∈ prepartitionTranslate v π ↔ ∃ K ∈ π, boxTranslate v K = J := by
  classical
  rw [← Prepartition.mem_boxes]
  simp [prepartitionTranslate]

theorem mem_prepartitionSwap {I : Box (Fin 2)} {π : Prepartition I} {J : Box (Fin 2)} :
    J ∈ prepartitionSwap π ↔ ∃ K ∈ π, boxSwap K = J := by
  classical
  rw [← Prepartition.mem_boxes]
  simp [prepartitionSwap]

theorem prepartitionScale_card {ι : Type*} (t : ℝ) (ht : 0 < t) {I : Box ι} (π : Prepartition I) :
    (prepartitionScale t ht π).boxes.card = π.boxes.card := by
  classical
  exact Finset.card_image_of_injective _ (boxScale_injective t ht)

theorem prepartitionTranslate_card {ι : Type*} (v : ι → ℝ) {I : Box ι} (π : Prepartition I) :
    (prepartitionTranslate v π).boxes.card = π.boxes.card := by
  classical
  exact Finset.card_image_of_injective _ (boxTranslate_injective v)

theorem prepartitionSwap_card {I : Box (Fin 2)} (π : Prepartition I) :
    (prepartitionSwap π).boxes.card = π.boxes.card := by
  classical
  exact Finset.card_image_of_injective _ boxSwap_injective

theorem isPartition_prepartitionScale {ι : Type*} (t : ℝ) (ht : 0 < t) {I : Box ι}
    {π : Prepartition I} (hπ : π.IsPartition) : (prepartitionScale t ht π).IsPartition := by
  intro x hx
  have hy : (fun i ↦ t⁻¹ * x i) ∈ I := by
    intro i
    have hi := hx i
    simp only [boxScale_lower, boxScale_upper, Set.mem_Ioc] at hi
    change t⁻¹ * x i ∈ Set.Ioc (I.lower i) (I.upper i)
    refine ⟨?_, ?_⟩
    · have h1 := mul_lt_mul_of_pos_left hi.1 (inv_pos.mpr ht)
      rwa [inv_mul_cancel_left₀ ht.ne'] at h1
    · have h2 := mul_le_mul_of_nonneg_left hi.2 (inv_pos.mpr ht).le
      rwa [inv_mul_cancel_left₀ ht.ne'] at h2
  obtain ⟨K, hK, hyK⟩ := hπ (fun i ↦ t⁻¹ * x i) hy
  refine ⟨boxScale t ht K, mem_prepartitionScale.mpr ⟨K, hK, rfl⟩, ?_⟩
  intro i
  have hi : K.lower i < t⁻¹ * x i ∧ t⁻¹ * x i ≤ K.upper i := hyK i
  simp only [boxScale_lower, boxScale_upper, Set.mem_Ioc]
  refine ⟨?_, ?_⟩
  · have h1 := mul_lt_mul_of_pos_left hi.1 ht
    rwa [mul_inv_cancel_left₀ ht.ne'] at h1
  · have h2 := mul_le_mul_of_nonneg_left hi.2 ht.le
    rwa [mul_inv_cancel_left₀ ht.ne'] at h2

theorem isPartition_prepartitionTranslate {ι : Type*} (v : ι → ℝ) {I : Box ι}
    {π : Prepartition I} (hπ : π.IsPartition) : (prepartitionTranslate v π).IsPartition := by
  intro x hx
  have hy : (fun i ↦ x i - v i) ∈ I := by
    intro i
    have hi := hx i
    simp only [boxTranslate_lower, boxTranslate_upper, Set.mem_Ioc] at hi
    exact ⟨by linarith, by linarith⟩
  obtain ⟨K, hK, hyK⟩ := hπ (fun i ↦ x i - v i) hy
  refine ⟨boxTranslate v K, mem_prepartitionTranslate.mpr ⟨K, hK, rfl⟩, ?_⟩
  intro i
  have hi : K.lower i < x i - v i ∧ x i - v i ≤ K.upper i := hyK i
  simp only [boxTranslate_lower, boxTranslate_upper, Set.mem_Ioc]
  exact ⟨by linarith, by linarith⟩

theorem isPartition_prepartitionSwap {I : Box (Fin 2)} {π : Prepartition I}
    (hπ : π.IsPartition) : (prepartitionSwap π).IsPartition := by
  intro x hx
  have hy : (fun i ↦ x (Fin.rev i)) ∈ I := by
    intro i
    simpa using hx (Fin.rev i)
  obtain ⟨K, hK, hyK⟩ := hπ (fun i ↦ x (Fin.rev i)) hy
  refine ⟨boxSwap K, mem_prepartitionSwap.mpr ⟨K, hK, rfl⟩, ?_⟩
  intro i
  simpa using hyK (Fin.rev i)

/-- Two boxes have disjoint half-open `Ioc` interiors iff they have disjoint open `Ioo`
interiors. -/
theorem box_disjoint_coe_iff_disjoint_Ioo {ι : Type*} {J₁ J₂ : Box ι} :
    Disjoint (J₁ : Set (ι → ℝ)) J₂ ↔ Disjoint (Box.Ioo J₁) (Box.Ioo J₂) := by
  constructor
  · exact fun h ↦ h.mono (Box.Ioo_subset_coe J₁) (Box.Ioo_subset_coe J₂)
  · intro h
    rw [Set.disjoint_left] at h ⊢
    intro x hx₁ hx₂
    let y : ι → ℝ := fun i ↦ (max (J₁.lower i) (J₂.lower i) + x i) / 2
    have hy₁ : y ∈ Box.Ioo J₁ := by
      intro i _
      have h1 := hx₁ i; have h2 := hx₂ i
      simp only [Set.mem_Ioc] at h1 h2
      have hm : max (J₁.lower i) (J₂.lower i) < x i := max_lt h1.1 h2.1
      change (max (J₁.lower i) (J₂.lower i) + x i) / 2 ∈ Set.Ioo (J₁.lower i) (J₁.upper i)
      exact ⟨by linarith [le_max_left (J₁.lower i) (J₂.lower i)], by linarith⟩
    have hy₂ : y ∈ Box.Ioo J₂ := by
      intro i _
      have h1 := hx₁ i; have h2 := hx₂ i
      simp only [Set.mem_Ioc] at h1 h2
      have hm : max (J₁.lower i) (J₂.lower i) < x i := max_lt h1.1 h2.1
      change (max (J₁.lower i) (J₂.lower i) + x i) / 2 ∈ Set.Ioo (J₂.lower i) (J₂.upper i)
      exact ⟨by linarith [le_max_right (J₁.lower i) (J₂.lower i)], by linarith⟩
    exact h hy₁ hy₂

/-- For any `BoxIntegral.Prepartition I`, `π.IsPartition` is equivalent to the closed boxes
`Box.Icc J` (`J ∈ π.boxes`) covering `Box.Icc I`. -/
theorem prepartition_isPartition_iff_closed_tiling {ι : Type*} {I : Box ι}
    (π : Prepartition I) :
    π.IsPartition ↔ (⋃ J ∈ π.boxes, Box.Icc J) = Box.Icc I := by
  constructor
  · intro hπ
    apply Set.Subset.antisymm
    · refine Set.iUnion₂_subset fun J hJ ↦ Box.le_iff_Icc.mp (π.le_of_mem hJ)
    · intro x hx
      have hxcl : x ∈ closure (I : Set (ι → ℝ)) := by
        rw [Box.coe_eq_pi, closure_pi_set]
        intro i _
        change x i ∈ closure (Set.Ioc (I.lower i) (I.upper i))
        rw [closure_Ioc (I.lower_lt_upper i).ne]
        exact ⟨hx.1 i, hx.2 i⟩
      have hpi_eq : π.iUnion = (I : Set (ι → ℝ)) := hπ.iUnion_eq
      rw [← hpi_eq, Prepartition.iUnion_def'] at hxcl
      have hcl_eq : closure (⋃ J ∈ π.boxes, (J : Set (ι → ℝ))) =
          ⋃ J ∈ π.boxes, closure (J : Set (ι → ℝ)) := by
        simpa using Set.Finite.closure_biUnion π.boxes.finite_toSet
          (f := fun J : Box ι ↦ (J : Set (ι → ℝ)))
      rw [hcl_eq] at hxcl
      rcases Set.mem_iUnion₂.mp hxcl with ⟨J, hJ, hxJ⟩
      refine Set.mem_iUnion₂.mpr ⟨J, hJ, ?_⟩
      rw [Box.coe_eq_pi, closure_pi_set] at hxJ
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi : x i ∈ closure (Set.Ioc (J.lower i) (J.upper i)) := hxJ i trivial
        rw [closure_Ioc (J.lower_lt_upper i).ne] at hi
        exact hi.1
      · have hi : x i ∈ closure (Set.Ioc (J.lower i) (J.upper i)) := hxJ i trivial
        rw [closure_Ioc (J.lower_lt_upper i).ne] at hi
        exact hi.2
  · intro hcov x hx
    have hseq : ∀ n : ℕ, ∃ J, ∃ (_ : J ∈ π.boxes),
        (fun i ↦ x i - (min (x i - I.lower i) 1) / (n + 2)) ∈ Box.Icc J := by
      intro n
      have hmem : (fun i ↦ x i - (min (x i - I.lower i) 1) / (n + 2)) ∈ Box.Icc I := by
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have h1 : 0 < x i - I.lower i := sub_pos.mpr (hx i).1
          have h2 : min (x i - I.lower i) 1 ≤ x i - I.lower i := min_le_left _ _
          have h3 : (0 : ℝ) ≤ min (x i - I.lower i) 1 := le_min h1.le zero_le_one
          have h4 : (min (x i - I.lower i) 1) / (n + 2 : ℝ) ≤ min (x i - I.lower i) 1 :=
            div_le_self h3 (by linarith)
          linarith
        · have h1 : 0 < x i - I.lower i := sub_pos.mpr (hx i).1
          have h3 : (0 : ℝ) ≤ min (x i - I.lower i) 1 := le_min h1.le zero_le_one
          have h4 : (0 : ℝ) ≤ (min (x i - I.lower i) 1) / (n + 2 : ℝ) := by positivity
          linarith [(hx i).2]
      rw [← hcov] at hmem
      exact Set.mem_iUnion₂.mp hmem
    choose J hJ_mem hJ_pt using hseq
    obtain ⟨J₀, hJ₀_inf⟩ := Finite.exists_infinite_fiber (fun n ↦ (⟨J n, hJ_mem n⟩ : π.boxes))
    have hJ₀_setinf : ((fun n ↦ (⟨J n, hJ_mem n⟩ : π.boxes)) ⁻¹' {J₀}).Infinite :=
      Set.infinite_coe_iff.mp hJ₀_inf
    refine ⟨J₀.1, J₀.2, ?_⟩
    intro i
    have hpos : 0 < min (x i - I.lower i) 1 := lt_min (sub_pos.mpr (hx i).1) zero_lt_one
    obtain ⟨n₀, hn₀⟩ := hJ₀_setinf.nonempty
    have hpt₀ := hJ_pt n₀
    rw [show J n₀ = J₀.1 from congr_arg Subtype.val hn₀] at hpt₀
    have hlow : J₀.1.lower i < x i := by
      have hdiv : 0 < (min (x i - I.lower i) 1) / (n₀ + 2 : ℝ) := by positivity
      linarith [hpt₀.1 i]
    have hupp : x i ≤ J₀.1.upper i := by
      by_contra hlt
      push Not at hlt
      obtain ⟨N, hN⟩ := exists_nat_gt ((min (x i - I.lower i) 1) / (x i - J₀.1.upper i))
      obtain ⟨n, hn_eq, hn_gt⟩ := hJ₀_setinf.exists_gt N
      have hpt := hJ_pt n
      rw [show J n = J₀.1 from congr_arg Subtype.val hn_eq] at hpt
      have hupper := hpt.2 i
      have hsub : 0 < x i - J₀.1.upper i := sub_pos.mpr hlt
      have hden : (N : ℝ) < (n + 2 : ℝ) := by
        have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_gt
        linarith
      have hdiv_lt : (min (x i - I.lower i) 1) / (n + 2 : ℝ) < x i - J₀.1.upper i := by
        rw [div_lt_iff₀ (by positivity)]
        have hN' : min (x i - I.lower i) 1 < (N : ℝ) * (x i - J₀.1.upper i) :=
          (div_lt_iff₀ hsub).mp hN
        nlinarith
      linarith
    exact ⟨hlow, hupp⟩

/-- Any finite collection `s` of axis-parallel closed boxes covering `Box.Icc I` with pairwise
disjoint interiors `Box.Ioo` canonically defines a `BoxIntegral.Prepartition I` satisfying
`IsPartition`. -/
def prepartitionOfClosedTiling {ι : Type*} {I : Box ι} (s : Finset (Box ι))
    (hcov : (⋃ J ∈ s, Box.Icc J) = Box.Icc I)
    (hdisj : Set.Pairwise (s : Set (Box ι)) (Function.onFun Disjoint Box.Ioo)) :
    {π : Prepartition I // π.boxes = s ∧ π.IsPartition} := by
  let π : Prepartition I :=
    { boxes := s
      le_of_mem' := fun J hJ ↦ by
        rw [Box.le_iff_Icc, ← hcov]
        exact Set.subset_biUnion_of_mem hJ
      pairwiseDisjoint := fun J₁ hJ₁ J₂ hJ₂ hne ↦
        box_disjoint_coe_iff_disjoint_Ioo.mpr (hdisj hJ₁ hJ₂ hne) }
  exact ⟨π, rfl, (prepartition_isPartition_iff_closed_tiling π).mpr hcov⟩

end

end Papers.arxiv_2201_11545
