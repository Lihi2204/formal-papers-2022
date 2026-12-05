module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.Defs
import Mathlib.Topology.Sequences

/-!
# Gromov–Hausdorff and Pointed Gromov–Hausdorff Preliminaries

This module formalizes the Hausdorff, Gromov–Hausdorff, and pointed Gromov–Hausdorff results from
Sections 2.1–2.2 and the Appendix of `arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological
Stability for non-compact metric spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo
Osorio Acevedo) on canonical `Mathlib` metric carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».hausdorffDist_eq_max_biSup_infDist`,
  `Papers.«arxiv-2204.06649».hausdorffDist_eq_max_iSup_iInf_dist`,
  `Papers.«arxiv-2204.06649».hausdorffDist_eq_sInf_epsTube`: Hausdorff distance formulas.
- `Papers.«arxiv-2204.06649».intrinsicGHDist_eq_ghDist`: equality between `intrinsicGHDist` and
  `GromovHausdorff.ghDist` on nonempty compact metric spaces.
- `Papers.«arxiv-2204.06649».exists_ghApprox_four_mul_inv`,
  `Papers.«arxiv-2204.06649».ghDist_le_three_halves_of_isGHApprox`,
  `Papers.«arxiv-2204.06649».ghApproxDist_le_two_mul_ghDist`,
  `Papers.«arxiv-2204.06649».two_mul_ghDist_le_three_mul_ghApproxDist`: `4ε`-inverses and
  Lemma 2.1.
- `Papers.«arxiv-2204.06649».exists_pointedGHApprox_four_mul_inv`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_iff_exists_seq`,
  `Papers.«arxiv-2204.06649».pointedGHApproxDist_eq_zero_iff_arePointedIsometric`: pointed
  approximations, convergence, and Proposition 2.1 (`\label{propeqclass}`).
- `Papers.«arxiv-2204.06649».IsPointedGHApprox.comp_two_mul_add`,
  `Papers.«arxiv-2204.06649».pointedGHApproxDist_triangle_two`: Proposition 5.1
  (`\label{p:tinq1}`).

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Sections 2.1–2.2
  (L160–329) and Appendix Section 5 (L1386–1485).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_06649

open Set Filter Function Metric GromovHausdorff Bornology
open scoped Topology ENNReal

universe u v w

/-! ### Open tubes, distortion helpers, and Hausdorff distance formulas -/

/-- Membership in `epsTube ε A` holds iff some point of `A` lies within distance `< ε`. -/
theorem mem_epsTube_iff {Z : Type*} [PseudoMetricSpace Z] {ε : ℝ} {A : Set Z} {z : Z} :
    z ∈ epsTube ε A ↔ ∃ a ∈ A, dist z a < ε := by
  simp only [epsTube_eq_biUnion_ball, mem_iUnion, mem_ball, exists_prop]

/-- Strict upper bound `edistortionOn i U < ENNReal.ofReal ε` with `0 < ε` yields `0 ≤ δ < ε`
bounding pairwise distortion on `U`. -/
theorem exists_lt_of_edistortionOn_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {i : X → Y} {U : Set X} {ε : ℝ} (hε : 0 < ε) (h : edistortionOn i U < ENNReal.ofReal ε) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < ε ∧ ∀ x₁ ∈ U, ∀ x₂ ∈ U, |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ δ := by
  have hne : edistortionOn i U ≠ ⊤ := ne_top_of_lt h
  exact ⟨(edistortionOn i U).toReal, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_lt_ofReal_iff hε).mp (by rwa [ENNReal.ofReal_toReal hne]), fun x₁ hx₁ x₂ hx₂ ↦
    abs_dist_sub_le_of_edistortionOn_le ENNReal.toReal_nonneg
      (by rw [ENNReal.ofReal_toReal hne]) hx₁ hx₂⟩

/-- Strict global distortion bound `edistortion i < ENNReal.ofReal ε` with `0 < ε` yields
`0 ≤ δ < ε` bounding global pairwise distortion. -/
theorem exists_lt_of_edistortion_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {i : X → Y} {ε : ℝ} (hε : 0 < ε) (h : edistortion i < ENNReal.ofReal ε) :
    ∃ δ : ℝ, 0 ≤ δ ∧ δ < ε ∧ ∀ x₁ x₂ : X, |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ δ := by
  obtain ⟨δ, hδ0, hδε, hdis⟩ := exists_lt_of_edistortionOn_lt hε h
  exact ⟨δ, hδ0, hδε, fun x₁ x₂ ↦ hdis x₁ (mem_univ x₁) x₂ (mem_univ x₂)⟩

private theorem abs_dist_sub_dist_le {Z : Type*} [PseudoMetricSpace Z] (a₁ b₁ a₂ b₂ : Z) :
    |dist a₁ a₂ - dist b₁ b₂| ≤ dist a₁ b₁ + dist a₂ b₂ := by
  have ht1 := dist_triangle4 a₁ b₁ b₂ a₂; have ht2 := dist_triangle4 b₁ a₁ a₂ b₂
  rw [dist_comm b₂ a₂] at ht1; rw [dist_comm b₁ a₁] at ht2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem biSup_infDist_le {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z} {r : ℝ}
    (hA : A.Nonempty) (hr : 0 ≤ r) (hle : ∀ a ∈ A, Metric.infDist a B ≤ r) :
    (⨆ a ∈ A, Metric.infDist a B) ≤ r := by
  have : Nonempty Z := hA.nonempty
  refine ciSup_le fun z ↦ ?_
  by_cases hz : z ∈ A
  · have : Nonempty (z ∈ A) := ⟨hz⟩; exact ciSup_le fun _ ↦ hle z hz
  · have : IsEmpty (z ∈ A) := ⟨hz⟩; rw [Real.iSup_of_isEmpty]; exact hr

private theorem infDist_le_biSup_of_mem {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) {a : Z} (ha : a ∈ A) :
    Metric.infDist a B ≤ ⨆ z ∈ A, Metric.infDist z B := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨a, ha⟩ hB hbA hbB
  have hbdd : BddAbove (range fun z : Z ↦ ⨆ (_ : z ∈ A), Metric.infDist z B) := by
    refine ⟨Metric.hausdorffDist A B, ?_⟩; rintro _ ⟨z, rfl⟩; dsimp only
    by_cases hz : z ∈ A
    · have : Nonempty (z ∈ A) := ⟨hz⟩
      exact ciSup_le fun _ ↦ Metric.infDist_le_hausdorffDist_of_mem hz hfin
    · have : IsEmpty (z ∈ A) := ⟨hz⟩; rw [Real.iSup_of_isEmpty]; exact Metric.hausdorffDist_nonneg
  have hbdd_in : BddAbove (range fun _ : a ∈ A ↦ Metric.infDist a B) :=
    ⟨Metric.infDist a B, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  exact (le_ciSup hbdd_in ha).trans (le_ciSup hbdd a)

/-- On nonempty bounded subsets `A, B`, the Hausdorff distance equals
`max (⨆ a ∈ A, Metric.infDist a B) (⨆ b ∈ B, Metric.infDist b A)`. -/
theorem hausdorffDist_eq_max_biSup_infDist {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    Metric.hausdorffDist A B =
      max (⨆ a ∈ A, Metric.infDist a B) (⨆ b ∈ B, Metric.infDist b A) := by
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfin' : Metric.hausdorffEDist B A ≠ ⊤ := by rwa [Metric.hausdorffEDist_comm]
  refine le_antisymm ?_ (max_le
    (biSup_infDist_le hA Metric.hausdorffDist_nonneg fun _ ha ↦
      Metric.infDist_le_hausdorffDist_of_mem ha hfin)
    (Metric.hausdorffDist_comm (s := A) (t := B) ▸
      biSup_infDist_le hB Metric.hausdorffDist_nonneg fun _ hb ↦
        Metric.infDist_le_hausdorffDist_of_mem hb hfin'))
  have ⟨a₀, ha₀⟩ := hA
  exact Metric.hausdorffDist_le_of_infDist
    (Metric.infDist_nonneg.trans
      ((infDist_le_biSup_of_mem hB hbA hbB ha₀).trans (le_max_left _ _)))
    (fun _ ha ↦ (infDist_le_biSup_of_mem hB hbA hbB ha).trans (le_max_left _ _))
    (fun _ hb ↦ (infDist_le_biSup_of_mem hA hbB hbA hb).trans (le_max_right _ _))

private theorem subtype_iSup_infDist_eq_biSup {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    (⨆ a : A, Metric.infDist (a : Z) B) = ⨆ a ∈ A, Metric.infDist a B := by
  have : Nonempty A := hA.to_subtype
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hbdd : BddAbove (range fun a : A ↦ Metric.infDist (a : Z) B) :=
    ⟨Metric.hausdorffDist A B, by
      rintro _ ⟨a, rfl⟩; exact Metric.infDist_le_hausdorffDist_of_mem a.2 hfin⟩
  exact le_antisymm (ciSup_le fun a ↦ infDist_le_biSup_of_mem hB hbA hbB a.2)
    (biSup_infDist_le hA (Metric.infDist_nonneg.trans (le_ciSup hbdd ⟨hA.choose, hA.choose_spec⟩))
      fun a ha ↦ le_ciSup hbdd ⟨a, ha⟩)

/-- On nonempty bounded subsets `A, B`, the Hausdorff distance equals
`max (⨆ a : A, ⨅ b : B, dist (a : Z) b) (⨆ b : B, ⨅ a : A, dist (a : Z) b)`. -/
theorem hausdorffDist_eq_max_iSup_iInf_dist {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    Metric.hausdorffDist A B =
      max (⨆ a : A, ⨅ b : B, dist (a : Z) b) (⨆ b : B, ⨅ a : A, dist (a : Z) b) := by
  have hcomm : ∀ b : B, (⨅ a : A, dist (a : Z) b) = Metric.infDist (b : Z) A := fun b ↦ by
    rw [Metric.infDist_eq_iInf]; exact iInf_congr fun a ↦ dist_comm (a : Z) (b : Z)
  simp_rw [← Metric.infDist_eq_iInf, hcomm, subtype_iSup_infDist_eq_biSup hA hB hbA hbB,
    subtype_iSup_infDist_eq_biSup hB hA hbB hbA]
  exact hausdorffDist_eq_max_biSup_infDist hA hB hbA hbB

/-- On nonempty bounded subsets `A, B`, the Hausdorff distance equals the infimum over `ε > 0`
such that `A ⊆ epsTube ε B` and `B ⊆ epsTube ε A`. -/
theorem hausdorffDist_eq_sInf_epsTube {Z : Type*} [PseudoMetricSpace Z] {A B : Set Z}
    (hA : A.Nonempty) (hB : B.Nonempty) (hbA : IsBounded A) (hbB : IsBounded B) :
    Metric.hausdorffDist A B = sInf {ε : ℝ | 0 < ε ∧ A ⊆ epsTube ε B ∧ B ⊆ epsTube ε A} := by
  set S : Set ℝ := {ε : ℝ | 0 < ε ∧ A ⊆ epsTube ε B ∧ B ⊆ epsTube ε A}
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hmem_add : ∀ δ > 0, Metric.hausdorffDist A B + δ ∈ S := fun δ hδ ↦ by
    have hd0 : 0 ≤ Metric.hausdorffDist A B := Metric.hausdorffDist_nonneg
    have hlt_r : Metric.hausdorffDist A B < Metric.hausdorffDist A B + δ := by linarith
    refine ⟨by positivity, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨b, hbB', hlt⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt ha hlt_r hfin
      exact mem_epsTube_iff.mpr ⟨b, hbB', hlt⟩
    · obtain ⟨a, haA', hlt⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hb hlt_r hfin
      exact mem_epsTube_iff.mpr ⟨a, haA', dist_comm a b ▸ hlt⟩
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun δ hδ ↦
    csInf_le ⟨0, fun ε hε ↦ hε.1.le⟩ (hmem_add δ hδ))
  exact le_csInf ⟨_, hmem_add 1 zero_lt_one⟩ fun ε ⟨hε0, hAB, hBA⟩ ↦
    Metric.hausdorffDist_le_of_mem_dist hε0.le
      (fun a ha ↦ let ⟨b, hb, h⟩ := mem_epsTube_iff.mp (hAB ha); ⟨b, hb, h.le⟩)
      (fun b hb ↦ let ⟨a, ha, h⟩ := mem_epsTube_iff.mp (hBA hb); ⟨a, ha, h.le⟩)

private theorem exists_ulift_coupling {X : Type u} {Y : Type v} {E : Type} [MetricSpace X]
    [MetricSpace Y] [MetricSpace E] (Φ : X → E) (Ψ : Y → E) (hΦ : Isometry Φ) (hΨ : Isometry Ψ) :
    ∃ (Z : Type (max u v)) (inst : MetricSpace Z) (φ : X → Z) (ψ : Y → Z),
      @Isometry X Z _ inst.toPseudoEMetricSpace φ ∧
      @Isometry Y Z _ inst.toPseudoEMetricSpace ψ ∧
      Metric.hausdorffDist (range Φ) (range Ψ) =
        @Metric.hausdorffDist Z inst.toPseudoMetricSpace (range φ) (range ψ) := by
  let instZ : MetricSpace (ULift.{max u v} E) :=
    MetricSpace.induced ULift.down Equiv.ulift.injective inferInstance
  have hup : @Isometry E (ULift.{max u v} E) _ instZ.toPseudoEMetricSpace ULift.up :=
    @Isometry.of_dist_eq E (ULift.{max u v} E) _ instZ.toPseudoMetricSpace ULift.up fun _ _ ↦ rfl
  refine ⟨ULift.{max u v} E, instZ, ULift.up ∘ Φ, ULift.up ∘ Ψ,
    @Isometry.comp _ _ _ _ _ instZ.toPseudoEMetricSpace _ _ hup hΦ,
    @Isometry.comp _ _ _ _ _ instZ.toPseudoEMetricSpace _ _ hup hΨ, ?_⟩
  let _ : MetricSpace (ULift.{max u v} E) := instZ
  rw [range_comp, range_comp, Metric.hausdorffDist_image hup]

/-- On nonempty compact metric spaces `X : Type u` and `Y : Type v`, `intrinsicGHDist X Y`
coincides with `GromovHausdorff.ghDist X Y`. -/
theorem intrinsicGHDist_eq_ghDist (X : Type u) (Y : Type v) [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    intrinsicGHDist X Y = GromovHausdorff.ghDist X Y := by
  rw [intrinsicGHDist_def]
  set S : Set ℝ := {r : ℝ | ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (φ : X → Z) (ψ : Y → Z),
    Isometry φ ∧ Isometry ψ ∧ r = Metric.hausdorffDist (range φ) (range ψ)}
  obtain ⟨Φ, Ψ, hΦ, hΨ, hgh⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  obtain ⟨Z, instZ, φ, ψ, hφ, hψ, hhd⟩ := exists_ulift_coupling Φ Ψ hΦ hΨ
  have hmem : GromovHausdorff.ghDist X Y ∈ S := ⟨Z, instZ, φ, ψ, hφ, hψ, hgh.trans hhd⟩
  have hle : ∀ r ∈ S, GromovHausdorff.ghDist X Y ≤ r := by
    rintro _ ⟨Z', inst, φ', ψ', hφ', hψ', rfl⟩
    let _ : MetricSpace Z' := inst; exact GromovHausdorff.ghDist_le_hausdorffDist hφ' hψ'
  exact le_antisymm (csInf_le ⟨GromovHausdorff.ghDist X Y, hle⟩ hmem) (le_csInf ⟨_, hmem⟩ hle)

/-! ### Compact `ε`-approximations, `4ε`-inverses, and comparison with `ghDist` -/

/-- Every `ε`-Gromov–Hausdorff approximation `i : X → Y` admits an approximate `4ε`-inverse
`i' : Y → X` with `dist (i' (i x)) x ≤ 3 * ε` and `dist (i (i' y)) y ≤ 3 * ε`. -/
theorem exists_ghApprox_four_mul_inv {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {i : X → Y} (hi : IsGHApprox ε i) :
    ∃ i' : Y → X, IsGHApprox (4 * ε) i' ∧
      (∀ x : X, dist (i' (i x)) x ≤ 3 * ε) ∧ (∀ y : Y, dist (i (i' y)) y ≤ 3 * ε) := by
  rcases isGHApprox_iff.mp hi with ⟨hε, hdis, htube⟩
  obtain ⟨δ, hδ0, hδε, hδ⟩ := exists_lt_of_edistortion_lt hε hdis
  have hcov : ∀ y : Y, ∃ x : X, dist (i x) y < ε := fun y ↦ by
    obtain ⟨_, ⟨x, rfl⟩, hyx⟩ := mem_epsTube_iff.mp (htube ▸ mem_univ y)
    exact ⟨x, dist_comm y (i x) ▸ hyx⟩
  choose i' hi' using hcov
  have hleft : ∀ x : X, dist (i' (i x)) x < 2 * ε := fun x ↦ by
    linarith [(abs_le.mp (hδ (i' (i x)) x)).1, hi' (i x)]
  refine ⟨i', isGHApprox_iff.mpr ⟨by positivity, ?_, ?_⟩,
    fun x ↦ (hleft x).le.trans (by linarith), fun y ↦ (hi' y).le.trans (by linarith)⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * ε + δ)) (edistortionOn_le_of_forall
      fun y₁ _ y₂ _ ↦ ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    have hd := hδ (i' y₁) (i' y₂); have ht := abs_dist_sub_dist_le (i (i' y₁)) y₁ (i (i' y₂)) y₂
    rw [abs_le] at hd ht ⊢
    exact ⟨by linarith [hi' y₁, hi' y₂], by linarith [hi' y₁, hi' y₂]⟩
  · exact eq_univ_of_forall fun x ↦ mem_epsTube_iff.mpr
      ⟨i' (i x), mem_range_self _, dist_comm x _ ▸ (hleft x).trans (by linarith)⟩

private theorem isGHApprox_const_one_side {A B : Type*} [PseudoMetricSpace A] [BoundedSpace A]
    [Nonempty A] [PseudoMetricSpace B] [BoundedSpace B] [Nonempty B] {ε : ℝ}
    (hdA : Metric.diam (univ : Set A) < ε) (hdB : Metric.diam (univ : Set B) < ε) :
    ∃ i : A → B, IsGHApprox ε i := by
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
  have hε0 : 0 < ε := Metric.diam_nonneg.trans_lt hdA
  refine ⟨fun _ ↦ b₀, isGHApprox_iff.mpr ⟨hε0,
    lt_of_le_of_lt (b := ENNReal.ofReal (Metric.diam (univ : Set A)))
      (edistortionOn_le_of_forall fun a₁ _ a₂ _ ↦ by
        simpa [abs_of_nonneg dist_nonneg] using
          Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›) (mem_univ a₁) (mem_univ a₂))
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hdA),
    eq_univ_of_forall fun b ↦ mem_epsTube_iff.mpr ⟨b₀, ⟨a₀, rfl⟩,
      (Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›)
        (mem_univ b) (mem_univ b₀)).trans_lt hdB⟩⟩⟩

/-- For bounded nonempty pseudometric spaces `X, Y` and any `ε` strictly exceeding both diameters,
constant maps give `ε`-Gromov–Hausdorff approximations in both directions. -/
theorem exists_isGHApprox_const_of_diam_lt {X Y : Type*} [PseudoMetricSpace X] [BoundedSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] {ε : ℝ}
    (hX : Metric.diam (univ : Set X) < ε) (hY : Metric.diam (univ : Set Y) < ε) :
    (∃ i : X → Y, IsGHApprox ε i) ∧ (∃ j : Y → X, IsGHApprox ε j) :=
  ⟨isGHApprox_const_one_side hX hY, isGHApprox_const_one_side hY hX⟩

/-- Nonnegativity of `ghApproxDist X Y`. -/
theorem ghApproxDist_nonneg (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    0 ≤ ghApproxDist X Y := by
  rw [ghApproxDist_def]
  set S := {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsGHApprox ε i) ∧ (∃ j : Y → X, IsGHApprox ε j)}
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · simp [hEmpty]
  · exact le_csInf hNe fun _ hε ↦ hε.1.le

/-- Symmetry of `ghApproxDist`. -/
theorem ghApproxDist_comm (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghApproxDist X Y = ghApproxDist Y X := by
  simp only [ghApproxDist_def]; congr 1; ext ε
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

/-- Self-distance `ghApproxDist X X = 0` on any pseudometric space. -/
@[simp]
theorem ghApproxDist_self (X : Type*) [PseudoMetricSpace X] : ghApproxDist X X = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (ghApproxDist_nonneg X X)
  rw [zero_add]
  have hid : IsGHApprox δ (id : X → X) := isGHApprox_iff.mpr ⟨hδ,
    lt_of_le_of_lt (b := ENNReal.ofReal 0) (edistortionOn_le_of_forall fun _ _ _ _ ↦ by simp)
      ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hδ),
    eq_univ_of_forall fun x ↦ mem_epsTube_iff.mpr ⟨x, ⟨x, rfl⟩, by simp [hδ]⟩⟩
  exact csInf_le ⟨0, fun _ hε ↦ hε.1.le⟩ ⟨hδ, ⟨id, hid⟩, ⟨id, hid⟩⟩

/-- If there exists an `ε`-Gromov–Hausdorff approximation `i : X → Y` between nonempty compact
metric spaces, then `GromovHausdorff.ghDist X Y ≤ (3 / 2) * ε`. -/
theorem ghDist_le_three_halves_of_isGHApprox {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {ε : ℝ} {i : X → Y} (hi : IsGHApprox ε i) :
    GromovHausdorff.ghDist X Y ≤ (3 / 2) * ε := by
  rcases isGHApprox_iff.mp hi with ⟨hε, hdis, htube⟩
  have hle := GromovHausdorff.ghDist_le_of_approx_subsets (s := (univ : Set X))
    (fun p ↦ i p.1) (ε₁ := 0) (ε₂ := ε) (ε₃ := ε) (fun x ↦ ⟨x, mem_univ x, by simp⟩)
    (fun y ↦ by
      obtain ⟨_, ⟨x, rfl⟩, hyx⟩ := mem_epsTube_iff.mp (htube ▸ mem_univ y)
      exact ⟨⟨x, mem_univ x⟩, hyx.le⟩)
    (fun x₁ x₂ ↦ by
      rw [abs_sub_comm]; exact abs_dist_sub_le_of_edistortion_le hε.le hdis.le x₁.1 x₂.1)
  linarith

private theorem isGHApprox_of_coupling {A B E : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    [PseudoMetricSpace E] {Φ : A → E} {Ψ : B → E} (hΦ : Isometry Φ) (hΨ : Isometry Ψ)
    {i : A → B} {j : B → A} {r ε : ℝ} (hr : 0 ≤ r) (h2r : 2 * r < ε)
    (hi : ∀ a, dist (Φ a) (Ψ (i a)) < r) (hj : ∀ b, dist (Ψ b) (Φ (j b)) < r) :
    IsGHApprox ε i := by
  have hε0 : 0 < ε := by linarith
  refine isGHApprox_iff.mpr ⟨hε0,
    lt_of_le_of_lt (b := ENNReal.ofReal (2 * r)) (edistortionOn_le_of_forall fun a₁ _ a₂ _ ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr h2r),
    eq_univ_of_forall fun b ↦ mem_epsTube_iff.mpr ⟨i (j b), mem_range_self _, ?_⟩⟩
  · rw [← hΨ.dist_eq, ← hΦ.dist_eq]
    have ht := abs_dist_sub_dist_le (Ψ (i a₁)) (Φ a₁) (Ψ (i a₂)) (Φ a₂)
    rw [dist_comm (Ψ (i a₁)) (Φ a₁), dist_comm (Ψ (i a₂)) (Φ a₂)] at ht; linarith [hi a₁, hi a₂]
  · rw [← hΨ.dist_eq]; linarith [dist_triangle (Ψ b) (Φ (j b)) (Ψ (i (j b))), hj b, hi (j b)]

/-- For nonempty compact metric spaces, `ghApproxDist X Y ≤ 2 * GromovHausdorff.ghDist X Y`. -/
theorem ghApproxDist_le_two_mul_ghDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    ghApproxDist X Y ≤ 2 * GromovHausdorff.ghDist X Y := by
  have hd0 : 0 ≤ GromovHausdorff.ghDist X Y :=
    GromovHausdorff.hausdorffDist_optimal (X := X) (Y := Y) ▸ Metric.hausdorffDist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, hgh⟩ := GromovHausdorff.ghDist_eq_hausdorffDist X Y
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty Φ)
    (range_nonempty Ψ) (isCompact_range hΦ.continuous).isBounded
    (isCompact_range hΨ.continuous).isBounded
  let r := GromovHausdorff.ghDist X Y + δ / 3
  have hr : Metric.hausdorffDist (range Φ) (range Ψ) < r := by change _ < _ + _; linarith [hgh]
  have hexX : ∀ x : X, ∃ y : Y, dist (Φ x) (Ψ y) < r := fun x ↦
    let ⟨_, ⟨y, rfl⟩, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (mem_range_self x) hr hfin; ⟨y, hxy⟩
  have hexY : ∀ y : Y, ∃ x : X, dist (Ψ y) (Φ x) < r := fun y ↦
    let ⟨_, ⟨x, rfl⟩, hxy⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt' (mem_range_self y) hr hfin;
    ⟨x, dist_comm (Φ x) (Ψ y) ▸ hxy⟩
  choose i hi using hexX; choose j hj using hexY
  exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨by positivity,
    ⟨i, isGHApprox_of_coupling hΦ hΨ (by positivity) (by change 2 * (_ + _) < _; linarith) hi hj⟩,
    ⟨j, isGHApprox_of_coupling hΨ hΦ (by positivity) (by change 2 * (_ + _) < _; linarith) hj hi⟩⟩

/-- For nonempty compact metric spaces,
`2 * GromovHausdorff.ghDist X Y ≤ 3 * ghApproxDist X Y`. -/
theorem two_mul_ghDist_le_three_mul_ghApproxDist (X : Type u) (Y : Type v)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    2 * GromovHausdorff.ghDist X Y ≤ 3 * ghApproxDist X Y := by
  set D := max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) + 1
  have hD := exists_isGHApprox_const_of_diam_lt (X := X) (Y := Y) (ε := D)
    (lt_of_le_of_lt (le_max_left _ _) (by linarith))
    (lt_of_le_of_lt (le_max_right _ _) (by linarith))
  have hle : (2 / 3 : ℝ) * GromovHausdorff.ghDist X Y ≤ ghApproxDist X Y :=
    le_csInf ⟨D, by positivity, hD.1, hD.2⟩ fun _ ⟨_, ⟨_, hi⟩, _⟩ ↦
      by linarith [ghDist_le_three_halves_of_isGHApprox hi]
  linarith

/-! ### Pointed Gromov–Hausdorff approximations, `4ε`-inverses, and convergence -/

/-- Upper ball inclusion `epsTube ε (i '' ball x r) ⊆ ball y (r + 2 * ε)` for `r ≤ 1 / ε` and
`IsPointedGHApprox ε x y i`. -/
theorem IsPointedGHApprox.epsTube_image_ball_subset {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε r : ℝ} {x : X} {y : Y} {i : X → Y}
    (hi : IsPointedGHApprox ε x y i) (hr : r ≤ 1 / ε) :
    epsTube ε (i '' Metric.ball x r) ⊆ Metric.ball y (r + 2 * ε) := fun z hz ↦ by
  obtain ⟨w, hw, hzw⟩ := mem_epsTube_iff.mp hz
  exact mem_ball.mpr (by linarith [mem_ball.mp (hi.image_ball_subset hr hw), dist_triangle z w y])

/-- Lower ball inclusion `ball y (r - 2 * ε) ⊆ epsTube ε (i '' ball x r)` for `r ≤ 1 / ε` and
`IsPointedGHApprox ε x y i`. -/
theorem IsPointedGHApprox.ball_sub_two_mul_subset_epsTube {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε r : ℝ} {x : X} {y : Y} {i : X → Y}
    (hi : IsPointedGHApprox ε x y i) (hr : r ≤ 1 / ε) :
    Metric.ball y (r - 2 * ε) ⊆ epsTube ε (i '' Metric.ball x r) := fun z hz ↦ by
  rcases isPointedGHApprox_iff.mp hi with ⟨hε, hix, hdis, hcov⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hzp⟩ :=
    mem_epsTube_iff.mp (hcov (Metric.ball_subset_ball (sub_le_sub hr (by linarith)) hz))
  have hd := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hε.le hdis.le hp
    (Metric.mem_ball_self (one_div_pos.mpr hε)))).1
  rw [hix] at hd
  have ht := dist_triangle (i p) z y; rw [dist_comm (i p) z] at ht
  have hz' : dist z y < r - 2 * ε := mem_ball.mp hz
  exact mem_epsTube_iff.mpr
    ⟨i p, ⟨p, mem_ball.mpr (by linarith only [hd, ht, hzp, hz']), rfl⟩, hzp⟩

/-- Scale monotonicity of `IsPointedGHApprox` up to factor `2`: if `2 * η ≤ ε` and
`IsPointedGHApprox η x y i`, then `IsPointedGHApprox ε x y i`. -/
theorem IsPointedGHApprox.mono_two_mul {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {η ε : ℝ} {x : X} {y : Y} {i : X → Y} (hηε : 2 * η ≤ ε) (hi : IsPointedGHApprox η x y i) :
    IsPointedGHApprox ε x y i := by
  rcases isPointedGHApprox_iff.mp hi with ⟨hη, hix, hdis, -⟩
  have hrad : 1 / ε ≤ 1 / η := one_div_le_one_div_of_le hη (by linarith)
  exact isPointedGHApprox_iff.mpr ⟨by linarith, hix,
    (edistortionOn_mono i (Metric.ball_subset_ball hrad)).trans_lt
      (hdis.trans_le (ENNReal.ofReal_le_ofReal (by linarith))),
    (Metric.ball_subset_ball (sub_le_sub_left hηε _)).trans
      ((hi.ball_sub_two_mul_subset_epsTube hrad).trans (Metric.thickening_mono (by linarith) _))⟩

/-- Every pointed isometric equivalence `h : X ≃ᵢ Y` with `h x = y` is an `ε`-pointed
Gromov–Hausdorff approximation for every `ε > 0`. -/
theorem isPointedGHApprox_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {y : Y} (h : X ≃ᵢ Y) (hxy : h x = y) {ε : ℝ} (hε : 0 < ε) :
    IsPointedGHApprox ε x y h := by
  refine isPointedGHApprox_iff.mpr ⟨hε, hxy,
    lt_of_le_of_lt (b := ENNReal.ofReal 0)
      (edistortionOn_le_of_forall fun _ _ _ _ ↦ by simp [h.dist_eq])
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hε), fun z hz ↦ ?_⟩
  have hz' : h.symm z ∈ Metric.ball x (1 / ε) := by
    rw [mem_ball] at hz ⊢
    have hd : dist (h.symm z) x = dist z y := by rw [← hxy]; simpa using h.symm.dist_eq z (h x)
    rw [hd]; exact hz.trans_le (sub_le_self _ hε.le)
  exact mem_epsTube_iff.mpr ⟨z, ⟨h.symm z, hz', by simp⟩, by simp [hε]⟩

/-- For any `ε > Real.sqrt 2`, the constant map sending every point of `X` to `y` is an
`ε`-pointed Gromov–Hausdorff approximation from `(X, x)` to `(Y, y)`. -/
theorem isPointedGHApprox_const_of_sqrt_two_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : X) (y : Y) {ε : ℝ} (hε : Real.sqrt 2 < ε) :
    IsPointedGHApprox ε x y (fun _ ↦ y) := by
  have hsqrt0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hε0 : 0 < ε := hsqrt0.trans hε
  have hsq : 2 < ε * ε := by nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hgt1 : 1 < ε := (Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two).trans hε
  refine isPointedGHApprox_iff.mpr ⟨hε0, rfl,
    lt_of_le_of_lt (b := ENNReal.ofReal (2 / ε))
      (edistortionOn_le_of_forall fun x₁ hx₁ x₂ hx₂ ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr ((div_lt_iff₀ hε0).mpr hsq)), ?_⟩
  · simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
    have ht := dist_triangle x₁ x x₂; rw [dist_comm x x₂] at ht
    exact ht.trans ((add_lt_add (mem_ball.mp hx₁) (mem_ball.mp hx₂)).le.trans_eq (by ring))
  · rw [Metric.ball_eq_empty.mpr (sub_nonpos.mpr (((div_le_one hε0).mpr hgt1.le).trans hgt1.le))]
    exact empty_subset _

private theorem pointedGHAdmissible_nonempty {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : X) (y : Y) :
    {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsPointedGHApprox ε x y i) ∧
      (∃ j : Y → X, IsPointedGHApprox ε y x j)}.Nonempty :=
  ⟨Real.sqrt 2 + 1, by linarith [Real.sqrt_nonneg 2],
    ⟨_, isPointedGHApprox_const_of_sqrt_two_lt x y (by linarith)⟩,
    ⟨_, isPointedGHApprox_const_of_sqrt_two_lt y x (by linarith)⟩⟩

/-- Nonnegativity of `pointedGHApproxDist`. -/
theorem pointedGHApproxDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : 0 ≤ pointedGHApproxDist x y :=
  le_csInf (pointedGHAdmissible_nonempty x y) fun _ hε ↦ hε.1.le

/-- Universal upper bound `pointedGHApproxDist x y ≤ Real.sqrt 2` on pointed spaces. -/
theorem pointedGHApproxDist_le_sqrt_two {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : pointedGHApproxDist x y ≤ Real.sqrt 2 :=
  le_of_forall_pos_le_add fun _ _ ↦ csInf_le ⟨0, fun _ hε ↦ hε.1.le⟩
    ⟨by linarith [Real.sqrt_nonneg 2],
      ⟨_, isPointedGHApprox_const_of_sqrt_two_lt x y (by linarith)⟩,
      ⟨_, isPointedGHApprox_const_of_sqrt_two_lt y x (by linarith)⟩⟩

/-- Self-distance `pointedGHApproxDist x x = 0` for any pointed pseudometric space `(X, x)`. -/
@[simp]
theorem pointedGHApproxDist_self {X : Type*} [PseudoMetricSpace X] (x : X) :
    pointedGHApproxDist x x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (pointedGHApproxDist_nonneg x x)
  rw [zero_add]
  have hid := isPointedGHApprox_of_isometryEquiv (IsometryEquiv.refl X) (x := x) rfl hε
  exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε, ⟨_, hid⟩, ⟨_, hid⟩⟩

/-- Symmetry of `pointedGHApproxDist`. -/
theorem pointedGHApproxDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : pointedGHApproxDist x y = pointedGHApproxDist y x := by
  simp only [pointedGHApproxDist_def]; congr 1; ext ε
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h3, h2⟩⟩

/-- Pointed `4ε`-approximate inverse: if `ε < 1 / 2` and `IsPointedGHApprox ε x y i`, then there
exists `j : Y → X` such that `IsPointedGHApprox (4 * ε) y x j`. -/
theorem exists_pointedGHApprox_four_mul_inv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {x : X} {y : Y} {i : X → Y}
    (hε_half : ε < 1 / 2) (hi : IsPointedGHApprox ε x y i) :
    ∃ j : Y → X, IsPointedGHApprox (4 * ε) y x j := by
  rcases isPointedGHApprox_iff.mp hi with ⟨hε, hix, hdis, hcov⟩
  obtain ⟨δ, hδ0, hδε, hδ⟩ := exists_lt_of_edistortionOn_lt hε hdis
  classical
  let j : Y → X := fun q ↦
    if h : q ≠ y ∧ ∃ p ∈ Metric.ball x (1 / ε), dist q (i p) < ε then h.2.choose else x
  have hjy : j y = x := by simp [j]
  have hrad_sub : 1 / (4 * ε) ≤ 1 / ε - ε := by
    rw [← sub_nonneg]
    have hnum : (1 / ε - ε) - 1 / (4 * ε) = (3 - 4 * ε ^ 2) / (4 * ε) := by field_simp; ring
    rw [hnum]; exact div_nonneg (by nlinarith) (by positivity)
  have hj_prop : ∀ q ∈ Metric.ball y (1 / ε - ε),
      j q ∈ Metric.ball x (1 / ε) ∧ dist q (i (j q)) < ε := fun q hq ↦ by
    by_cases hqy : q = y
    · subst hqy; exact ⟨hjy ▸ Metric.mem_ball_self (one_div_pos.mpr hε), by simp [hjy, hix, hε]⟩
    · obtain ⟨_, ⟨p, hp, rfl⟩, hqp⟩ := mem_epsTube_iff.mp (hcov hq)
      have hex : q ≠ y ∧ ∃ p ∈ Metric.ball x (1 / ε), dist q (i p) < ε := ⟨hqy, p, hp, hqp⟩
      have hjq : j q = hex.2.choose := by
        dsimp only [j]; exact dite_eq_left_of_eq_true (eq_true hex)
      rw [hjq]; exact hex.2.choose_spec
  refine ⟨j, isPointedGHApprox_iff.mpr ⟨by positivity, hjy, ?_, ?_⟩⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (2 * ε + δ)) (edistortionOn_le_of_forall
      fun q₁ hq₁ q₂ hq₂ ↦ ?_) ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (by linarith only [hε, hδε]))
    have ⟨hjq₁, hdq₁⟩ := hj_prop q₁ (Metric.ball_subset_ball hrad_sub hq₁)
    have ⟨hjq₂, hdq₂⟩ := hj_prop q₂ (Metric.ball_subset_ball hrad_sub hq₂)
    have hd := hδ (j q₁) hjq₁ (j q₂) hjq₂
    have ht := abs_dist_sub_dist_le (i (j q₁)) q₁ (i (j q₂)) q₂
    rw [dist_comm (i (j q₁)) q₁, dist_comm (i (j q₂)) q₂] at ht; rw [abs_le] at hd ht ⊢
    exact ⟨by linarith only [hd.1, hd.2, ht.1, ht.2, hdq₁, hdq₂],
      by linarith only [hd.1, hd.2, ht.1, ht.2, hdq₁, hdq₂]⟩
  · by_cases hball : 1 / (4 * ε) - 4 * ε ≤ 0
    · rw [Metric.ball_eq_empty.mpr hball]; exact empty_subset _
    · intro p hp
      have hdiv4 : 1 / (4 * ε) ≤ 1 / ε := one_div_le_one_div_of_le hε (by linarith only [hε])
      have hp_big : p ∈ Metric.ball x (1 / ε) :=
        Metric.ball_subset_ball ((sub_le_self _ (by positivity)).trans hdiv4) hp
      have hd_ip := (abs_le.mp (hδ p hp_big x (Metric.mem_ball_self (one_div_pos.mpr hε)))).2
      rw [hix] at hd_ip
      have hip_ball : i p ∈ Metric.ball y (1 / (4 * ε)) := mem_ball.mpr <|
        (show dist (i p) y ≤ dist p x + δ by linarith only [hd_ip]).trans_lt
          ((add_lt_add (mem_ball.mp hp) hδε).trans_le
            (by rw [sub_add]; exact sub_le_self _ (by linarith only [hε])))
      have ⟨hjip, hdip⟩ := hj_prop (i p) (Metric.ball_subset_ball hrad_sub hip_ball)
      have hd_p := (abs_le.mp (hδ p hp_big (j (i p)) hjip)).1
      exact mem_epsTube_iff.mpr
        ⟨j (i p), ⟨i p, hip_ball, rfl⟩, by linarith only [hd_p, hdip, hδε, hε]⟩

/-- Characterization of pointed Gromov–Hausdorff convergence `(X_k, x_k) → (X, x)` via existence
of a sequence `ε_k → 0` and `ε_k`-pointed approximations `i_k : X_k → X`. -/
theorem tendstoPointedGHApprox_iff_exists_seq {Xk : ℕ → Type*} {X : Type*}
    [∀ k, PseudoMetricSpace (Xk k)] [PseudoMetricSpace X] {xSeq : ∀ k, Xk k} {x : X} :
    TendstoPointedGHApprox xSeq x ↔
      ∃ εSeq : ℕ → ℝ, Tendsto εSeq atTop (𝓝 0) ∧
        ∀ k, ∃ i : Xk k → X, IsPointedGHApprox (εSeq k) (xSeq k) x i := by
  rw [tendstoPointedGHApprox_iff]; constructor
  · intro hlim
    have hex : ∀ k : ℕ, ∃ η : ℝ, 0 < η ∧
        η < pointedGHApproxDist (xSeq k) x + 1 / (k + 1 : ℝ) ∧
        ∃ i : Xk k → X, IsPointedGHApprox η (xSeq k) x i := fun k ↦ by
      obtain ⟨η, ⟨hη0, hi, -⟩, hηlt⟩ := exists_lt_of_csInf_lt
        (pointedGHAdmissible_nonempty (xSeq k) x)
        (lt_add_of_pos_right _ (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)))
      exact ⟨η, hη0, hηlt, hi⟩
    choose εSeq hε0 hεlt hi using hex
    refine ⟨εSeq, squeeze_zero (fun k ↦ (hε0 k).le) (fun k ↦ (hεlt k).le) ?_, hi⟩
    simpa only [add_zero] using hlim.add tendsto_one_div_add_atTop_nhds_zero_nat
  · rintro ⟨εSeq, hlim, hi⟩
    have hev : ∀ᶠ k in atTop, εSeq k < 1 / 2 := (tendsto_order.mp hlim).2 (1 / 2) (by norm_num)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ pointedGHApproxDist_nonneg _ _)
      (hev.mono fun k hk ↦ ?_) (by simpa only [mul_zero] using hlim.const_mul 4)
    obtain ⟨i, hik⟩ := hi k
    have hεk0 : 0 < εSeq k := (isPointedGHApprox_iff.mp hik).1
    obtain ⟨j, hjk⟩ := exists_pointedGHApprox_four_mul_inv hk hik
    exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩
      ⟨by positivity, ⟨i, hik.mono_two_mul (by linarith only [hεk0])⟩, ⟨j, hjk⟩⟩

/-! ### Isometric rigidity of `pointedGHApproxDist` on proper metric spaces -/

private theorem lt_one_div_of_lt_inv {ε R : ℝ} (hε : 0 < ε) (hlt : ε < 1 / (R + 1)) :
    R < 1 / ε := by
  have hdiv := one_div_lt_one_div_of_lt hε hlt
  rw [one_div_one_div] at hdiv; exact (lt_add_one R).trans hdiv

/-- On proper pointed metric spaces `(X, x)` and `(Y, y)`, `pointedGHApproxDist x y = 0` holds if
and only if `(X, x)` and `(Y, y)` are pointed isometric (`ArePointedIsometric x y`). -/
theorem pointedGHApproxDist_eq_zero_iff_arePointedIsometric {X : Type u} {Y : Type v}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y] (x : X) (y : Y) :
    pointedGHApproxDist x y = 0 ↔ ArePointedIsometric x y := by
  rw [arePointedIsometric_iff]; constructor
  · intro h0
    have hex : ∀ k : ℕ, ∃ (ε : ℝ) (i : X → Y),
        0 < ε ∧ ε < 1 / (k + 1 : ℝ) ∧ IsPointedGHApprox ε x y i := fun k ↦ by
      have hlt : pointedGHApproxDist x y < 1 / (k + 1 : ℝ) := by rw [h0]; positivity
      obtain ⟨ε, ⟨hε0, ⟨i, hi⟩, -⟩, hεlt⟩ := exists_lt_of_csInf_lt
        (pointedGHAdmissible_nonempty x y) (pointedGHApproxDist_def x y ▸ hlt)
      exact ⟨ε, i, hε0, hεlt, hi⟩
    choose ε f hε0 hεlt hf using hex
    have hlim : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun k ↦ (hε0 k).le) (fun k ↦ (hεlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have : Nonempty X := ⟨x⟩
    let a : ℕ → X := fun n ↦ Nat.casesOn n x (TopologicalSpace.denseSeq X)
    have ha_dense : Dense (range a) := (TopologicalSpace.denseRange_denseSeq X).mono fun _ ↦ by
      rintro ⟨k, rfl⟩; exact ⟨k + 1, rfl⟩
    let K : ℕ → Set Y := fun n ↦ Metric.closedBall y (dist (a n) x + 1)
    have _ : ∀ n, CompactSpace (K n) := fun n ↦
      isCompact_iff_compactSpace.mp (isCompact_closedBall y _)
    have hyK : ∀ n, y ∈ K n := fun _ ↦ Metric.mem_closedBall_self (by positivity)
    have hev_mem : ∀ n, ∀ᶠ k in atTop, f k (a n) ∈ K n := fun n ↦ by
      refine ((tendsto_order.mp hlim).2 _
        (lt_min zero_lt_one (by positivity : 0 < 1 / (dist (a n) x + 1)))).mono fun k hk ↦ ?_
      have hrad := lt_one_div_of_lt_inv (hε0 k) (lt_min_iff.mp hk).2
      have hfk := isPointedGHApprox_iff.mp (hf k)
      have hd := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le (hε0 k).le hfk.2.2.1.le
        (Metric.mem_ball.mpr hrad) (Metric.mem_ball_self (one_div_pos.mpr (hε0 k))))).2
      rw [hfk.2.1] at hd
      exact Metric.mem_closedBall.mpr (by linarith only [hd, (lt_min_iff.mp hk).1])
    classical
    let seqP : ℕ → ∀ n : ℕ, K n := fun k n ↦
      if h : f k (a n) ∈ K n then ⟨f k (a n), h⟩ else ⟨y, hyK n⟩
    obtain ⟨limP, -, φ, hφ_mono, hφ_lim⟩ := IsCompact.tendsto_subseq
      (isCompact_univ : IsCompact (univ : Set (∀ n, K n))) fun k ↦ mem_univ (seqP k)
    let b : ℕ → Y := fun n ↦ (limP n).1
    have hb_lim : ∀ n, Tendsto (fun k ↦ f (φ k) (a n)) atTop (𝓝 (b n)) := fun n ↦
      (continuous_subtype_val.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hφ_lim) n)).congr'
        ((hφ_mono.tendsto_atTop.eventually (hev_mem n)).mono fun k hk ↦ by simp [seqP, hk])
    have hb0 : b 0 = y := tendsto_nhds_unique (hb_lim 0) <|
      Tendsto.congr (fun k ↦ ((isPointedGHApprox_iff.mp (hf (φ k))).2.1).symm) tendsto_const_nhds
    have hb_dist : ∀ m n, dist (b m) (b n) = dist (a m) (a n) := fun m n ↦
      tendsto_nhds_unique ((hb_lim m).dist (hb_lim n)) <| Metric.tendsto_nhds.mpr fun δ hδ ↦
        ((tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
          (lt_min hδ (by positivity : 0 < 1 / (max (dist (a m) x) (dist (a n) x) + 1)))).mono
          fun k hk ↦ by
            have hrad := lt_one_div_of_lt_inv (hε0 (φ k)) (lt_min_iff.mp hk).2
            rw [Real.dist_eq]
            exact (abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le
              (isPointedGHApprox_iff.mp (hf (φ k))).2.2.1.le
              (Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hrad))
              (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hrad))).trans_lt
                (lt_min_iff.mp hk).1
    let g_sub : range a → Y := fun w ↦ b w.2.choose
    have hg_isom : Isometry g_sub := Isometry.of_dist_eq fun u v ↦ by
      change dist (b u.2.choose) (b v.2.choose) = dist u.1 v.1
      rw [hb_dist, u.2.choose_spec, v.2.choose_spec]
    let ι : X → Y := ha_dense.extend g_sub
    have hι_cont : Continuous ι :=
      (ha_dense.uniformContinuous_extend hg_isom.uniformContinuous).continuous
    have hι_on : ∀ n, ι (a n) = b n := fun n ↦
      (ha_dense.extend_of_ind hg_isom.uniformContinuous ⟨a n, ⟨n, rfl⟩⟩).trans <|
        eq_of_dist_eq_zero (by
          change dist (b (⟨n, rfl⟩ : a n ∈ range a).choose) (b n) = 0
          rw [hb_dist, (⟨n, rfl⟩ : a n ∈ range a).choose_spec, dist_self])
    have hι_isom : Isometry ι := Isometry.of_dist_eq fun u₁ u₂ ↦ closure_minimal
      (by rintro ⟨_, _⟩ ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩; simp [Set.mem_ofPred_eq, hι_on, hb_dist])
      (isClosed_eq ((hι_cont.comp continuous_fst).dist (hι_cont.comp continuous_snd))
        (continuous_fst.dist continuous_snd)) ((ha_dense.prod ha_dense) (u₁, u₂))
    have hpt_lim : ∀ w : X, Tendsto (fun k ↦ f (φ k) w) atTop (𝓝 (ι w)) := fun w ↦ by
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      obtain ⟨_, ⟨n, rfl⟩, hwn⟩ := Metric.mem_closure_iff.mp (ha_dense w) (δ / 4) (by positivity)
      have hev1 : ∀ᶠ k in atTop,
          ε (φ k) < min (δ / 4) (1 / (max (dist w x) (dist (a n) x) + 1)) :=
        (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
          (lt_min (by positivity) (by positivity))
      have hev2 : ∀ᶠ k in atTop, dist (f (φ k) (a n)) (ι (a n)) < δ / 4 := by
        rw [hι_on n]; exact Metric.tendsto_nhds.mp (hb_lim n) (δ / 4) (by positivity)
      refine (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ ?_
      have hrad := lt_one_div_of_lt_inv (hε0 (φ k)) (lt_min_iff.mp hk1).2
      have hdf := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le
        (isPointedGHApprox_iff.mp (hf (φ k))).2.2.1.le
        (Metric.mem_ball.mpr ((le_max_left _ _).trans_lt hrad))
        (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hrad)))).2
      have htri := dist_triangle4 (f (φ k) w) (f (φ k) (a n)) (ι (a n)) (ι w)
      rw [hι_isom.dist_eq (a n) w, dist_comm (a n) w] at htri
      linarith only [hdf, htri, hwn, (lt_min_iff.mp hk1).1, hk2]
    have hι_surj : Function.Surjective ι := fun v ↦ by
      set r := dist v y + 2; have hr_def : r = dist v y + 2 := rfl
      have hev_v : ∀ᶠ k in atTop, ε (φ k) < min 1 (1 / (r + 1)) :=
        (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 _
          (lt_min zero_lt_one (by positivity))
      have hex_w : ∀ k : ℕ, ∃ w : X, (ε (φ k) < min 1 (1 / (r + 1)) →
          dist v (f (φ k) w) < ε (φ k)) ∧ w ∈ Metric.closedBall x r := fun k ↦ by
        by_cases hk : ε (φ k) < min 1 (1 / (r + 1))
        · have hrad := lt_one_div_of_lt_inv (hε0 (φ k)) (lt_min_iff.mp hk).2
          have hk1 := (lt_min_iff.mp hk).1; have hfk := isPointedGHApprox_iff.mp (hf (φ k))
          have hvB : v ∈ Metric.ball y (1 / ε (φ k) - ε (φ k)) := Metric.mem_ball.mpr <|
            (show dist v y < r - 1 by linarith only [hr_def]).trans_le (sub_le_sub hrad.le hk1.le)
          obtain ⟨_, ⟨w, hwB, rfl⟩, hvw⟩ := mem_epsTube_iff.mp (hfk.2.2.2 hvB)
          have hd := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le (hε0 (φ k)).le hfk.2.2.1.le
            hwB (Metric.mem_ball_self (one_div_pos.mpr (hε0 (φ k)))))).1
          rw [hfk.2.1] at hd
          have ht := dist_triangle (f (φ k) w) v y; rw [dist_comm (f (φ k) w) v] at ht
          exact ⟨w, fun _ ↦ hvw,
            Metric.mem_closedBall.mpr (by linarith only [hd, ht, hvw, hk1, hr_def])⟩
        · exact ⟨x, fun h' ↦ (hk h').elim, Metric.mem_closedBall_self (by positivity)⟩
      choose w hw_prop hw_ball using hex_w
      obtain ⟨u, -, ψ, hψ_mono, hψ_lim⟩ :=
        IsCompact.tendsto_subseq (isCompact_closedBall x r) hw_ball
      refine ⟨u, tendsto_nhds_unique (f := fun m ↦ f (φ (ψ m)) (w (ψ m))) (l := atTop) ?_ ?_⟩
      · refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
        have hev_u : ∀ᶠ m in atTop, dist (w (ψ m)) u < δ / 3 :=
          Metric.tendsto_nhds.mp hψ_lim (δ / 3) (by positivity)
        have hev_fu : ∀ᶠ m in atTop, dist (f (φ (ψ m)) u) (ι u) < δ / 3 :=
          Metric.tendsto_nhds.mp ((hpt_lim u).comp hψ_mono.tendsto_atTop) (δ / 3) (by positivity)
        have hev_εm : ∀ᶠ m in atTop, ε (φ (ψ m)) < min (δ / 3) (1 / (max r (dist u x) + 1)) :=
          (tendsto_order.mp (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).2 _
            (lt_min (by positivity) (by positivity))
        refine (hev_u.and (hev_fu.and hev_εm)).mono fun m ⟨hmu, hmfu, hmε⟩ ↦ ?_
        have hrad := lt_one_div_of_lt_inv (hε0 (φ (ψ m))) (lt_min_iff.mp hmε).2
        have hdf := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le (hε0 (φ (ψ m))).le
          (isPointedGHApprox_iff.mp (hf (φ (ψ m)))).2.2.1.le
          (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hw_ball (ψ m))).trans_lt
            ((le_max_left _ _).trans_lt hrad)))
          (Metric.mem_ball.mpr ((le_max_right _ _).trans_lt hrad)))).2
        have ht := dist_triangle (f (φ (ψ m)) (w (ψ m))) (f (φ (ψ m)) u) (ι u)
        linarith only [hdf, ht, hmu, hmfu, (lt_min_iff.mp hmε).1]
      · refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ((hψ_mono.tendsto_atTop.eventually hev_v).and
          ((tendsto_order.mp (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).2 δ hδ)).mono
          fun m ⟨hm1, hm2⟩ ↦ dist_comm v _ ▸ (hw_prop (ψ m) hm1).trans hm2
    exact ⟨{ toEquiv := Equiv.ofBijective ι ⟨hι_isom.injective, hι_surj⟩
             isometry_toFun := hι_isom }, (hι_on 0).trans hb0⟩
  · rintro ⟨h, rfl⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (pointedGHApproxDist_nonneg x (h x))
    rw [zero_add]
    exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε,
      ⟨h, isPointedGHApprox_of_isometryEquiv h rfl hε⟩,
      ⟨h.symm, isPointedGHApprox_of_isometryEquiv h.symm (by simp) hε⟩⟩

/-! ### Composition of pointed approximations and factor-`2` triangle inequality -/

/-- Composition of pointed Gromov–Hausdorff approximations: if `ε₁₂ < 11 / 20`, `ε₂₃ < 11 / 20`,
`IsPointedGHApprox ε₁₂ x₁ x₂ i₁₂`, and `IsPointedGHApprox ε₂₃ x₂ x₃ i₂₃`, then
`IsPointedGHApprox (2 * (ε₁₂ + ε₂₃)) x₁ x₃ (i₂₃ ∘ i₁₂)`. -/
theorem IsPointedGHApprox.comp_two_mul_add {X₁ X₂ X₃ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace X₃] {ε₁₂ ε₂₃ : ℝ} {x₁ : X₁} {x₂ : X₂} {x₃ : X₃}
    {i₁₂ : X₁ → X₂} {i₂₃ : X₂ → X₃} (h12 : ε₁₂ < 11 / 20) (h23 : ε₂₃ < 11 / 20)
    (hi₁₂ : IsPointedGHApprox ε₁₂ x₁ x₂ i₁₂) (hi₂₃ : IsPointedGHApprox ε₂₃ x₂ x₃ i₂₃) :
    IsPointedGHApprox (2 * (ε₁₂ + ε₂₃)) x₁ x₃ (i₂₃ ∘ i₁₂) := by
  rcases isPointedGHApprox_iff.mp hi₁₂ with ⟨hε₁₂, hix₁₂, hdis₁₂, hcov₁₂⟩
  rcases isPointedGHApprox_iff.mp hi₂₃ with ⟨hε₂₃, hix₂₃, hdis₂₃, hcov₂₃⟩
  set ε₁₃ := 2 * (ε₁₂ + ε₂₃); have hε₁₃_def : ε₁₃ = 2 * (ε₁₂ + ε₂₃) := rfl
  have hε₁₃ : 0 < ε₁₃ := by positivity
  have hrad_12 : 1 / ε₁₃ ≤ 1 / ε₁₂ :=
    one_div_le_one_div_of_le hε₁₂ (by linarith only [hε₁₂, hε₂₃, hε₁₃_def])
  have hrad_img : 1 / ε₁₃ + ε₁₂ ≤ 1 / ε₂₃ := by
    rw [← sub_nonneg]
    have hdiff : 1 / ε₂₃ - (1 / ε₁₃ + ε₁₂) =
        (2 * ε₁₂ * (1 - ε₂₃ * (ε₁₂ + ε₂₃)) + ε₂₃) / (ε₂₃ * ε₁₃) := by
      change 1 / ε₂₃ - (1 / (2 * (ε₁₂ + ε₂₃)) + ε₁₂) =
        (2 * ε₁₂ * (1 - ε₂₃ * (ε₁₂ + ε₂₃)) + ε₂₃) / (ε₂₃ * (2 * (ε₁₂ + ε₂₃)))
      field_simp; ring
    rw [hdiff]
    have hprod : ε₂₃ * (ε₁₂ + ε₂₃) < 1 := by nlinarith only [h12, h23, hε₁₂, hε₂₃]
    exact div_nonneg (by nlinarith only [hprod, hε₁₂, hε₂₃]) (by positivity)
  have himg_ball : ∀ p ∈ Metric.ball x₁ (1 / ε₁₃), i₁₂ p ∈ Metric.ball x₂ (1 / ε₂₃) :=
    fun p hp ↦ Metric.ball_subset_ball hrad_img (hi₁₂.image_ball_subset hrad_12 ⟨p, hp, rfl⟩)
  refine isPointedGHApprox_iff.mpr ⟨hε₁₃, by simp [hix₁₂, hix₂₃], ?_, ?_⟩
  · refine lt_of_le_of_lt (b := ENNReal.ofReal (ε₁₂ + ε₂₃)) (edistortionOn_le_of_forall
      fun p₁ hp₁ p₂ hp₂ ↦ ?_) ((ENNReal.ofReal_lt_ofReal_iff hε₁₃).mpr
      (by linarith only [hε₁₂, hε₂₃, hε₁₃_def]))
    have hd1 := abs_dist_sub_le_of_edistortionOn_le hε₁₂.le hdis₁₂.le
      (Metric.ball_subset_ball hrad_12 hp₁) (Metric.ball_subset_ball hrad_12 hp₂)
    have hd2 := abs_dist_sub_le_of_edistortionOn_le hε₂₃.le hdis₂₃.le
      (himg_ball p₁ hp₁) (himg_ball p₂ hp₂)
    simp only [Function.comp_apply]; rw [abs_le] at hd1 hd2 ⊢
    exact ⟨by linarith only [hd1.1, hd1.2, hd2.1, hd2.2],
      by linarith only [hd1.1, hd1.2, hd2.1, hd2.2]⟩
  · by_cases hball : 1 / ε₁₃ - ε₁₃ ≤ 0
    · rw [Metric.ball_eq_empty.mpr hball]; exact empty_subset _
    · intro p₃ hp₃
      have hrad_23 : 1 / ε₁₃ ≤ 1 / ε₂₃ :=
        one_div_le_one_div_of_le hε₂₃ (by linarith only [hε₁₂, hε₂₃, hε₁₃_def])
      obtain ⟨_, ⟨p₂, hp₂B, rfl⟩, hp₃₂⟩ := mem_epsTube_iff.mp (hcov₂₃ (Metric.ball_subset_ball
        (sub_le_sub hrad_23 (by linarith only [hε₁₂, hε₂₃, hε₁₃_def])) hp₃))
      have hd_p₂ := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hε₂₃.le hdis₂₃.le
        hp₂B (Metric.mem_ball_self (one_div_pos.mpr hε₂₃)))).1
      rw [hix₂₃] at hd_p₂
      have hp₂_step : dist p₂ x₂ < dist p₃ x₃ + 2 * ε₂₃ := by
        have ht := dist_triangle (i₂₃ p₂) p₃ x₃; rw [dist_comm (i₂₃ p₂) p₃] at ht
        linarith only [hd_p₂, ht, hp₃₂]
      have hp₂_dist : dist p₂ x₂ < 1 / ε₁₃ - 2 * ε₁₂ :=
        hp₂_step.trans ((add_lt_add_of_lt_of_le (mem_ball.mp hp₃) le_rfl).trans_eq
          (by rw [hε₁₃_def]; ring))
      obtain ⟨_, ⟨p₁, hp₁B, rfl⟩, hp₂₁⟩ := mem_epsTube_iff.mp (hcov₁₂ (Metric.mem_ball.mpr
        (hp₂_dist.trans_le (sub_le_sub hrad_12 (by linarith only [hε₁₂])))))
      have hd_p₁ := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hε₁₂.le hdis₁₂.le
        hp₁B (Metric.mem_ball_self (one_div_pos.mpr hε₁₂)))).1
      rw [hix₁₂] at hd_p₁
      have hp₁_step : dist p₁ x₁ < dist p₂ x₂ + 2 * ε₁₂ := by
        have ht := dist_triangle (i₁₂ p₁) p₂ x₂; rw [dist_comm (i₁₂ p₁) p₂] at ht
        linarith only [hd_p₁, ht, hp₂₁]
      have hp₁_13 : p₁ ∈ Metric.ball x₁ (1 / ε₁₃) := mem_ball.mpr <|
        hp₁_step.trans ((add_lt_add_of_lt_of_le hp₂_dist le_rfl).trans_eq (sub_add_cancel _ _))
      have hd_img := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le
        hε₂₃.le hdis₂₃.le (himg_ball p₁ hp₁_13) hp₂B)).2
      refine mem_epsTube_iff.mpr ⟨(i₂₃ ∘ i₁₂) p₁, ⟨p₁, hp₁_13, rfl⟩, ?_⟩
      simp only [Function.comp_apply]
      have ht := dist_triangle p₃ (i₂₃ p₂) (i₂₃ (i₁₂ p₁))
      rw [dist_comm (i₂₃ p₂) (i₂₃ (i₁₂ p₁))] at ht; rw [dist_comm (i₁₂ p₁) p₂] at hd_img
      linarith only [ht, hd_img, hp₃₂, hp₂₁, hε₁₂, hε₂₃, hε₁₃_def]

/-- Factor-`2` triangle inequality for `pointedGHApproxDist`: if
`pointedGHApproxDist x₁ x₂ ≤ 1 / 2` and `pointedGHApproxDist x₂ x₃ ≤ 1 / 2`, then
`pointedGHApproxDist x₁ x₃ ≤ 2 * (pointedGHApproxDist x₁ x₂ + pointedGHApproxDist x₂ x₃)`. -/
theorem pointedGHApproxDist_triangle_two {X₁ X₂ X₃ : Type*} [PseudoMetricSpace X₁]
    [PseudoMetricSpace X₂] [PseudoMetricSpace X₃] (x₁ : X₁) (x₂ : X₂) (x₃ : X₃)
    (h12 : pointedGHApproxDist x₁ x₂ ≤ 1 / 2) (h23 : pointedGHApproxDist x₂ x₃ ≤ 1 / 2) :
    pointedGHApproxDist x₁ x₃ ≤ 2 * (pointedGHApproxDist x₁ x₂ + pointedGHApproxDist x₂ x₃) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set δ := min (η / 5) (1 / 30); have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ30 : δ ≤ 1 / 30 := min_le_right _ _
  have hδη : 4 * δ ≤ η := by linarith [min_le_left (η / 5) (1 / 30)]
  obtain ⟨ε₁₂, ⟨_, ⟨i₁₂, hi₁₂⟩, ⟨j₂₁, hj₂₁⟩⟩, hε₁₂lt⟩ := exists_lt_of_csInf_lt
    (pointedGHAdmissible_nonempty x₁ x₂) (lt_add_of_pos_right (pointedGHApproxDist x₁ x₂) hδ0)
  obtain ⟨ε₂₃, ⟨_, ⟨i₂₃, hi₂₃⟩, ⟨j₃₂, hj₃₂⟩⟩, hε₂₃lt⟩ := exists_lt_of_csInf_lt
    (pointedGHAdmissible_nonempty x₂ x₃) (lt_add_of_pos_right (pointedGHApproxDist x₂ x₃) hδ0)
  have hle : pointedGHApproxDist x₁ x₃ ≤ 2 * (ε₁₂ + ε₂₃) := csInf_le ⟨0, fun _ hr ↦ hr.1.le⟩
    ⟨by positivity, ⟨_, hi₁₂.comp_two_mul_add (by linarith) (by linarith) hi₂₃⟩,
      ⟨_, add_comm ε₂₃ ε₁₂ ▸ hj₃₂.comp_two_mul_add (by linarith) (by linarith) hj₂₁⟩⟩
  linarith

end Papers.arxiv_2204_06649
