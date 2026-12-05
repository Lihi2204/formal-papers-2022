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

public import Papers.arxiv_2204_06649.GromovHausdorffPrelims
import Mathlib.Topology.Sequences

/-!
# Compact `C^0`-Gromov–Hausdorff Distance

This module formalizes Remark 2.2, Theorem 2.1 (all 7 items), and the Gromov–Hausdorff comparison
bound for the compact `C^0`-Gromov–Hausdorff distance `c0GHDist` from Section 2.5 of
`arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for non-compact metric
spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical `Mathlib`
metric carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».ghApproxDist_eq_diam_of_unique`,
  `Papers.«arxiv-2204.06649».c0GHDist_id_eq_diam_of_unique`: singleton-target diameter identities.
- `Papers.«arxiv-2204.06649».c0GHDist_le_c0Dist`,
  `Papers.«arxiv-2204.06649».exists_c0GHDist_lt_c0Dist`: comparison with `c0Dist` and strict
  separation witness on `Set.Icc (0 : ℝ) 1`.
- `Papers.«arxiv-2204.06649».ghApproxDist_le_c0GHDist`,
  `Papers.«arxiv-2204.06649».c0GHDist_id_eq_ghApproxDist`: comparison with `ghApproxDist` and
  identity-map formula.
- `Papers.«arxiv-2204.06649».c0GHDist_eq_zero_iff_areIsometricallyConjugate`: isometric-conjugacy
  rigidity on nonempty compact metric spaces when `g` is continuous.
- `Papers.«arxiv-2204.06649».c0GHDist_comm`,
  `Papers.«arxiv-2204.06649».c0GHDist_triangle_two`,
  `Papers.«arxiv-2204.06649».c0GHDist_nonneg`,
  `Papers.«arxiv-2204.06649».exists_c0GHDist_admissible_of_bounded`,
  `Papers.«arxiv-2204.06649».c0GHDist_le_max_diam`: symmetry, factor-`2` triangle inequality,
  nonnegativity, and finite diameter upper bound.
- `Papers.«arxiv-2204.06649».isometry_and_surjective_of_tendsto_c0GHDist_zero`: isometric limit
  closure under `c0GHDist` convergence on a compact metric space.
- `Papers.«arxiv-2204.06649».ghDist_lt_three_halves_of_c0GHDist_lt`,
  `Papers.«arxiv-2204.06649».ghDist_le_three_halves_of_c0GHDist_lt`: `3 / 2` Gromov–Hausdorff
  bound from `c0GHDist f g < ε`.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 2.5:
  Remark 2.2 (`\label{strong GH0}`, L662–665), Theorem 2.1 (`\label{Thm:AM1}`, L669–687), and
  the `(3 / 2) * ε` bound (L825–826).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_06649

open Set Filter Function Metric GromovHausdorff Bornology
open scoped Topology ENNReal

universe u v

/-! ### Admissibility, nonnegativity, symmetry, and finite diameter bounds -/

private def c0GHAdmissibleSet {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : Set ℝ :=
  {ε : ℝ | 0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
    IsGHApprox ε i ∧ IsGHApprox ε j ∧
    ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε ∧
    ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε}

private theorem ec0Dist_comm {X Y : Type*} [PseudoMetricSpace Y] (u v : X → Y) :
    ec0Dist u v = ec0Dist v u :=
  iSup_congr fun x ↦ edist_comm (u x) (v x)

private theorem exists_lt_of_ec0Dist_lt {X Y : Type*} [PseudoMetricSpace Y]
    {u v : X → Y} {ε : ℝ} (hε : 0 < ε) (h : ec0Dist u v < ENNReal.ofReal ε) :
    ∃ c : ℝ, 0 ≤ c ∧ c < ε ∧ ∀ x : X, dist (u x) (v x) ≤ c := by
  have hne : ec0Dist u v ≠ ⊤ := ne_top_of_lt h
  exact ⟨(ec0Dist u v).toReal, ENNReal.toReal_nonneg,
    (ENNReal.ofReal_lt_ofReal_iff hε).mp (by rwa [ENNReal.ofReal_toReal hne]),
    dist_le_of_ec0Dist_le ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hne])⟩

/-- Nonnegativity of `c0GHDist f g`. -/
theorem c0GHDist_nonneg {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : 0 ≤ c0GHDist f g := by
  change 0 ≤ sInf (c0GHAdmissibleSet f g)
  set S := c0GHAdmissibleSet f g
  rcases S.eq_empty_or_nonempty with hEmpty | hNe
  · simp [hEmpty]
  · exact le_csInf hNe fun _ hε ↦ hε.1.le

/-- Symmetry of `c0GHDist`: `c0GHDist f g = c0GHDist g f`. -/
theorem c0GHDist_comm {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : c0GHDist f g = c0GHDist g f := by
  simp only [c0GHDist_def]; congr 1; ext ε
  constructor
  · rintro ⟨hε, i, j, hi, hj, hgi, hjg⟩
    exact ⟨hε, j, i, hj, hi, ec0Dist_comm (f ∘ j) (j ∘ g) ▸ hjg,
      ec0Dist_comm (i ∘ f) (g ∘ i) ▸ hgi⟩
  · rintro ⟨hε, j, i, hj, hi, hfj, hif⟩
    exact ⟨hε, i, j, hi, hj, ec0Dist_comm (i ∘ f) (g ∘ i) ▸ hif,
      ec0Dist_comm (f ∘ j) (j ∘ g) ▸ hfj⟩

/-- On nonempty bounded pseudometric spaces `X, Y`, every `ε` strictly exceeding both diameters
admits constant `ε`-approximations witnessing admissibility for `c0GHDist f g`. -/
theorem exists_c0GHDist_admissible_of_bounded {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y]
    (f : X → X) (g : Y → Y) {ε : ℝ}
    (hX : Metric.diam (univ : Set X) < ε) (hY : Metric.diam (univ : Set Y) < ε) :
    0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
      IsGHApprox ε i ∧ IsGHApprox ε j ∧
      ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε ∧
      ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hε0 : 0 < ε := Metric.diam_nonneg.trans_lt hX
  have hi : IsGHApprox ε (fun _ : X ↦ y₀) := isGHApprox_iff.mpr ⟨hε0,
    lt_of_le_of_lt (b := ENNReal.ofReal (Metric.diam (univ : Set X)))
      (edistortionOn_le_of_forall fun x₁ _ x₂ _ ↦ by
        simpa [abs_of_nonneg dist_nonneg] using
          Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›) (mem_univ x₁) (mem_univ x₂))
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hX),
    eq_univ_of_forall fun y ↦ mem_epsTube_iff.mpr ⟨y₀, ⟨x₀, rfl⟩,
      (Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›)
        (mem_univ y) (mem_univ y₀)).trans_lt hY⟩⟩
  have hj : IsGHApprox ε (fun _ : Y ↦ x₀) := isGHApprox_iff.mpr ⟨hε0,
    lt_of_le_of_lt (b := ENNReal.ofReal (Metric.diam (univ : Set Y)))
      (edistortionOn_le_of_forall fun y₁ _ y₂ _ ↦ by
        simpa [abs_of_nonneg dist_nonneg] using
          Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›) (mem_univ y₁) (mem_univ y₂))
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hY),
    eq_univ_of_forall fun x ↦ mem_epsTube_iff.mpr ⟨x₀, ⟨y₀, rfl⟩,
      (Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›)
        (mem_univ x) (mem_univ x₀)).trans_lt hX⟩⟩
  refine ⟨hε0, fun _ ↦ y₀, fun _ ↦ x₀, hi, hj,
    lt_of_le_of_lt (b := ENNReal.ofReal (Metric.diam (univ : Set Y)))
      (ec0Dist_le_of_forall fun _ ↦ Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›)
        (mem_univ (g y₀)) (mem_univ y₀)) ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hY),
    lt_of_le_of_lt (b := ENNReal.ofReal (Metric.diam (univ : Set X)))
      (ec0Dist_le_of_forall fun _ ↦ Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›)
        (mem_univ x₀) (mem_univ (f x₀))) ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hX)⟩

private theorem c0GHAdmissibleSet_nonempty {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] (f : X → X) (g : Y → Y) :
    (c0GHAdmissibleSet f g).Nonempty :=
  ⟨max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) + 1,
    exists_c0GHDist_admissible_of_bounded f g
      (lt_of_le_of_lt (le_max_left _ _) (by linarith))
      (lt_of_le_of_lt (le_max_right _ _) (by linarith))⟩

/-- Finite diameter bound `c0GHDist f g ≤ max (diam univ) (diam univ)` on nonempty bounded
pseudometric spaces. -/
theorem c0GHDist_le_max_diam {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] (f : X → X) (g : Y → Y) :
    c0GHDist f g ≤ max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) :=
  le_of_forall_pos_le_add fun δ hδ ↦ csInf_le ⟨0, fun _ hε ↦ hε.1.le⟩ <|
    exists_c0GHDist_admissible_of_bounded f g
      (lt_of_le_of_lt (le_max_left _ _) (by linarith))
      (lt_of_le_of_lt (le_max_right _ _) (by linarith))

/-! ### Comparison with `ghApproxDist`, `ghDist`, Remark 2.2, and `c0Dist` -/

/-- On nonempty bounded pseudometric spaces, `ghApproxDist X Y ≤ c0GHDist f g`. -/
theorem ghApproxDist_le_c0GHDist {X Y : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] (f : X → X) (g : Y → Y) :
    ghApproxDist X Y ≤ c0GHDist f g :=
  le_csInf (c0GHAdmissibleSet_nonempty f g) fun _ ⟨hε, i, j, hi, hj, _, _⟩ ↦
    csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε, ⟨i, hi⟩, ⟨j, hj⟩⟩

/-- Identity-map formula `c0GHDist id id = ghApproxDist X Y` on nonempty bounded spaces. -/
theorem c0GHDist_id_eq_ghApproxDist (X Y : Type*)
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y] :
    c0GHDist (id : X → X) (id : Y → Y) = ghApproxDist X Y := by
  refine le_antisymm ?_ (ghApproxDist_le_c0GHDist id id)
  set D := max (Metric.diam (univ : Set X)) (Metric.diam (univ : Set Y)) + 1
  have hD := exists_isGHApprox_const_of_diam_lt (X := X) (Y := Y) (ε := D)
    (lt_of_le_of_lt (le_max_left _ _) (by linarith))
    (lt_of_le_of_lt (le_max_right _ _) (by linarith))
  refine le_csInf ⟨D, by positivity, hD.1, hD.2⟩ fun ε ⟨hε, ⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ?_
  have h0 : ENNReal.ofReal 0 < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hε
  exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε, i, j, hi, hj,
    lt_of_le_of_lt (ec0Dist_le_of_forall fun _ ↦ by simp) h0,
    lt_of_le_of_lt (ec0Dist_le_of_forall fun _ ↦ by simp) h0⟩

/-- When `Y` is a singleton metric space and `X` is a nonempty compact metric space,
`ghApproxDist X Y = Metric.diam (univ : Set X)`. -/
theorem ghApproxDist_eq_diam_of_unique (X Y : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [Unique Y] :
    ghApproxDist X Y = Metric.diam (univ : Set X) := by
  have : BoundedSpace Y := ⟨Metric.isBounded_iff.mpr ⟨0, fun a _ b _ ↦ by
    rw [Subsingleton.elim a b, dist_self]⟩⟩
  have hdiamY : Metric.diam (univ : Set Y) = 0 := by simp [subsingleton_univ.eq_singleton_of_mem
    (mem_univ (default : Y))]
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) ?_
  · have hpair := exists_isGHApprox_const_of_diam_lt (X := X) (Y := Y)
      (ε := Metric.diam (univ : Set X) + δ) (by linarith)
      (by rw [hdiamY]; linarith [Metric.diam_nonneg (s := (univ : Set X))])
    exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩
      ⟨by linarith [Metric.diam_nonneg (s := (univ : Set X))], hpair.1, hpair.2⟩
  · refine Metric.diam_le_of_forall_dist_le (ghApproxDist_nonneg X Y) fun x₁ _ x₂ _ ↦ ?_
    have hD := exists_isGHApprox_const_of_diam_lt (X := X) (Y := Y)
      (ε := Metric.diam (univ : Set X) + 1) (by linarith)
      (by rw [hdiamY]; linarith [Metric.diam_nonneg (s := (univ : Set X))])
    refine le_csInf ⟨_, by linarith [Metric.diam_nonneg (s := (univ : Set X))], hD.1, hD.2⟩
      fun ε ⟨hε, ⟨i, hi⟩, _⟩ ↦ ?_
    have hd := abs_dist_sub_le_of_edistortion_le hε.le (isGHApprox_iff.mp hi).2.1.le x₁ x₂
    have hiy : i x₁ = i x₂ := Subsingleton.elim _ _
    simpa [hiy, abs_of_nonneg dist_nonneg] using hd

/-- When `Y` is a singleton metric space and `X` is a nonempty compact metric space,
`c0GHDist (id : X → X) (id : Y → Y) = Metric.diam (univ : Set X)`. -/
theorem c0GHDist_id_eq_diam_of_unique (X Y : Type*)
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [Unique Y] :
    c0GHDist (id : X → X) (id : Y → Y) = Metric.diam (univ : Set X) := by
  have : BoundedSpace Y := ⟨Metric.isBounded_iff.mpr ⟨0, fun a _ b _ ↦ by
    rw [Subsingleton.elim a b, dist_self]⟩⟩
  rw [c0GHDist_id_eq_ghApproxDist, ghApproxDist_eq_diam_of_unique]

/-- Strict `(3 / 2) * ε` Gromov–Hausdorff bound: on nonempty compact metric spaces, if
`c0GHDist f g < ε`, then `GromovHausdorff.ghDist X Y < (3 / 2) * ε`. -/
theorem ghDist_lt_three_halves_of_c0GHDist_lt {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → X} {g : Y → Y} {ε : ℝ} (h : c0GHDist f g < ε) :
    GromovHausdorff.ghDist X Y < (3 / 2) * ε := by
  obtain ⟨η, ⟨hη0, i, _, hi, _, _, _⟩, hηlt⟩ :=
    exists_lt_of_csInf_lt (c0GHAdmissibleSet_nonempty f g) h
  linarith [ghDist_le_three_halves_of_isGHApprox hi]

/-- On nonempty compact metric spaces, `c0GHDist f g < ε` implies
`GromovHausdorff.ghDist X Y ≤ (3 / 2) * ε`. -/
theorem ghDist_le_three_halves_of_c0GHDist_lt {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → X} {g : Y → Y} {ε : ℝ} (h : c0GHDist f g < ε) :
    GromovHausdorff.ghDist X Y ≤ (3 / 2) * ε :=
  (ghDist_lt_three_halves_of_c0GHDist_lt h).le

/-- On a bounded pseudometric space `X`, `c0GHDist f g ≤ c0Dist f g` for all `f, g : X → X`. -/
theorem c0GHDist_le_c0Dist {X : Type*} [PseudoMetricSpace X] [BoundedSpace X] (f g : X → X) :
    c0GHDist f g ≤ c0Dist f g := by
  have hfin : ec0Dist f g ≠ ⊤ := by
    rcases isEmpty_or_nonempty X with hE | hN
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (ec0Dist_le_of_forall (c := 0) fun x ↦ (hE.false x).elim)
    · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <| ec0Dist_le_of_forall fun x ↦
        Metric.dist_le_diam_of_mem (isBounded_univ.mpr ‹_›) (mem_univ (f x)) (mem_univ (g x))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := c0Dist f g + δ
  have hε0 : 0 < ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hδ
  have hid : IsGHApprox ε (id : X → X) := isGHApprox_iff.mpr ⟨hε0,
    lt_of_le_of_lt (b := ENNReal.ofReal 0) (edistortionOn_le_of_forall fun _ _ _ _ ↦ by simp)
      ((ENNReal.ofReal_lt_ofReal_iff hε0).mpr hε0),
    eq_univ_of_forall fun x ↦ mem_epsTube_iff.mpr ⟨x, ⟨x, rfl⟩, by simp [hε0]⟩⟩
  have hlt : ec0Dist g f < ENNReal.ofReal ε := by
    rw [ec0Dist_comm, ← ENNReal.ofReal_toReal hfin]
    exact (ENNReal.ofReal_lt_ofReal_iff hε0).mpr (lt_add_of_pos_right (c0Dist f g) hδ)
  exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε0, id, id, hid, hid, hlt, hlt⟩

/-- Every pair of isometrically conjugate self-maps has `c0GHDist f g = 0`. -/
theorem c0GHDist_eq_zero_of_areIsometricallyConjugate {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → X} {g : Y → Y}
    (hconj : AreIsometricallyConjugate f g) : c0GHDist f g = 0 := by
  obtain ⟨h, hfg⟩ := areIsometricallyConjugate_iff.mp hconj
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (c0GHDist_nonneg f g)
  rw [zero_add]
  have hh : IsGHApprox ε h := isGHApprox_iff.mpr ⟨hε,
    lt_of_le_of_lt (b := ENNReal.ofReal 0)
      (edistortionOn_le_of_forall fun _ _ _ _ ↦ by simp [h.dist_eq])
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hε),
    eq_univ_of_forall fun y ↦ mem_epsTube_iff.mpr ⟨y, ⟨h.symm y, by simp⟩, by simp [hε]⟩⟩
  have hhs : IsGHApprox ε h.symm := isGHApprox_iff.mpr ⟨hε,
    lt_of_le_of_lt (b := ENNReal.ofReal 0)
      (edistortionOn_le_of_forall fun _ _ _ _ ↦ by simp [h.symm.dist_eq])
      ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hε),
    eq_univ_of_forall fun x ↦ mem_epsTube_iff.mpr ⟨x, ⟨h x, by simp⟩, by simp [hε]⟩⟩
  have h0 : ENNReal.ofReal 0 < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hε
  have hgi : ec0Dist (g ∘ h) (h ∘ f) < ENNReal.ofReal ε :=
    lt_of_le_of_lt (ec0Dist_le_of_forall fun x ↦ by simp [Function.comp_apply, hfg x]) h0
  have hjg : ec0Dist (h.symm ∘ g) (f ∘ h.symm) < ENNReal.ofReal ε :=
    lt_of_le_of_lt (ec0Dist_le_of_forall fun y ↦ by
      have hy : h (f (h.symm y)) = g y := by simpa using hfg (h.symm y)
      have hy' : h.symm (g y) = f (h.symm y) := by rw [← hy, h.symm_apply_apply]
      simp [Function.comp_apply, hy']) h0
  exact csInf_le ⟨0, fun _ hη ↦ hη.1.le⟩ ⟨hε, h, h.symm, hh, hhs, hgi, hjg⟩

/-- Concrete witness on the compact unit interval `Set.Icc (0 : ℝ) 1` showing that the inequality
`c0GHDist f g ≤ c0Dist f g` can be strict (`c0GHDist f g = 0 < c0Dist f g`). -/
theorem exists_c0GHDist_lt_c0Dist :
    ∃ (f g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1),
      Continuous f ∧ Continuous g ∧ c0GHDist f g = 0 ∧ 0 < c0Dist f g := by
  let p₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let p₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let f : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ p₀
  let g : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ p₁
  let rev : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 :=
    fun p ↦ ⟨1 - p.1, ⟨by linarith [p.2.2], by linarith [p.2.1]⟩⟩
  have hrev_inv : Function.Involutive rev := fun p ↦ Subtype.ext (by simp [rev])
  have hrev_isom : Isometry rev := Isometry.of_dist_eq fun p q ↦ by
    change |(1 - p.1) - (1 - q.1)| = |p.1 - q.1|
    rw [show (1 - p.1) - (1 - q.1) = -(p.1 - q.1) by ring, abs_neg]
  let h : Set.Icc (0 : ℝ) 1 ≃ᵢ Set.Icc (0 : ℝ) 1 :=
    { toEquiv := hrev_inv.toPerm, isometry_toFun := hrev_isom }
  have hconj : AreIsometricallyConjugate f g :=
    ⟨h, fun _ ↦ Subtype.ext (by change 1 - (0 : ℝ) = 1; norm_num)⟩
  have hec0 : ec0Dist f g = 1 := by
    have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨p₀⟩
    have hed : ∀ p, edist (f p) (g p) = 1 := fun _ ↦ by
      rw [edist_dist]; change ENNReal.ofReal |(0 : ℝ) - 1| = 1; norm_num
    change (⨆ p, edist (f p) (g p)) = 1
    simp [hed]
  have hc0_pos : 0 < c0Dist f g := by
    change 0 < (ec0Dist f g).toReal; rw [hec0]; norm_num
  exact ⟨f, g, continuous_const, continuous_const,
    c0GHDist_eq_zero_of_areIsometricallyConjugate hconj, hc0_pos⟩

/-! ### Factor-`2` triangle inequality, isometric rigidity, and isometric limit closure -/

private theorem comp_isGHApprox_two_mul_add {A B C : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace C] {Δ₁ Δ₂ : ℝ} {i : A → B} {l : B → C}
    (hi : IsGHApprox Δ₁ i) (hl : IsGHApprox Δ₂ l) :
    IsGHApprox (2 * (Δ₁ + Δ₂)) (l ∘ i) := by
  rcases isGHApprox_iff.mp hi with ⟨hΔ₁, hdis₁, htube₁⟩
  rcases isGHApprox_iff.mp hl with ⟨hΔ₂, hdis₂, htube₂⟩
  obtain ⟨δ₁, hδ₁0, hδ₁lt, hδ₁⟩ := exists_lt_of_edistortion_lt hΔ₁ hdis₁
  obtain ⟨δ₂, hδ₂0, hδ₂lt, hδ₂⟩ := exists_lt_of_edistortion_lt hΔ₂ hdis₂
  refine isGHApprox_iff.mpr ⟨by positivity,
    lt_of_le_of_lt (b := ENNReal.ofReal (δ₁ + δ₂)) (edistortionOn_le_of_forall fun a₁ _ a₂ _ ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)),
    eq_univ_of_forall fun c ↦ ?_⟩
  · have h1 := hδ₁ a₁ a₂; have h2 := hδ₂ (i a₁) (i a₂)
    simp only [Function.comp_apply]; rw [abs_le] at h1 h2 ⊢
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨_, ⟨b, rfl⟩, hcb⟩ := mem_epsTube_iff.mp (htube₂ ▸ mem_univ c)
    obtain ⟨_, ⟨a, rfl⟩, hba⟩ := mem_epsTube_iff.mp (htube₁ ▸ mem_univ b)
    have hlb := (abs_le.mp (hδ₂ b (i a))).2
    exact mem_epsTube_iff.mpr ⟨(l ∘ i) a, mem_range_self _,
      by simp only [Function.comp_apply]; linarith [dist_triangle c (l b) (l (i a))]⟩

/-- Factor-`2` triangle inequality for `c0GHDist` on nonempty bounded pseudometric spaces:
`c0GHDist f g ≤ 2 * (c0GHDist f r + c0GHDist r g)`. -/
theorem c0GHDist_triangle_two {X Y Z : Type*}
    [PseudoMetricSpace X] [BoundedSpace X] [Nonempty X]
    [PseudoMetricSpace Y] [BoundedSpace Y] [Nonempty Y]
    [PseudoMetricSpace Z] [BoundedSpace Z] [Nonempty Z]
    (f : X → X) (r : Z → Z) (g : Y → Y) :
    c0GHDist f g ≤ 2 * (c0GHDist f r + c0GHDist r g) := by
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨Δ₁, ⟨hΔ₁, i, j, hi, hj, hri, hjr⟩, hΔ₁lt⟩ := exists_lt_of_csInf_lt
    (c0GHAdmissibleSet_nonempty f r)
    (lt_add_of_pos_right (c0GHDist f r) (by positivity : 0 < η / 5))
  obtain ⟨Δ₂, ⟨hΔ₂, l, k, hl, hk, hgl, hkg⟩, hΔ₂lt⟩ := exists_lt_of_csInf_lt
    (c0GHAdmissibleSet_nonempty r g)
    (lt_add_of_pos_right (c0GHDist r g) (by positivity : 0 < η / 5))
  obtain ⟨δj, _, hδjlt, hδj⟩ := exists_lt_of_edistortion_lt hΔ₁ (isGHApprox_iff.mp hj).2.1
  obtain ⟨δl, _, hδllt, hδl⟩ := exists_lt_of_edistortion_lt hΔ₂ (isGHApprox_iff.mp hl).2.1
  obtain ⟨c₁, _, hc₁lt, hc₁⟩ := exists_lt_of_ec0Dist_lt hΔ₁ hri
  obtain ⟨c₁', _, hc₁'lt, hc₁'⟩ := exists_lt_of_ec0Dist_lt hΔ₁ hjr
  obtain ⟨c₂, _, hc₂lt, hc₂⟩ := exists_lt_of_ec0Dist_lt hΔ₂ hgl
  obtain ⟨c₂', _, hc₂'lt, hc₂'⟩ := exists_lt_of_ec0Dist_lt hΔ₂ hkg
  have hgli : ec0Dist (g ∘ (l ∘ i)) ((l ∘ i) ∘ f) < ENNReal.ofReal (2 * (Δ₁ + Δ₂)) := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal (c₂ + c₁ + δl)) (ec0Dist_le_of_forall fun x ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    simp only [Function.comp_apply]
    have ht := dist_triangle (g (l (i x))) (l (r (i x))) (l (i (f x)))
    have hl_step := (abs_le.mp (hδl (r (i x)) (i (f x)))).2
    have h2 : dist (g (l (i x))) (l (r (i x))) ≤ c₂ := hc₂ (i x)
    have h1 : dist (r (i x)) (i (f x)) ≤ c₁ := hc₁ x
    linarith
  have hjkg : ec0Dist ((j ∘ k) ∘ g) (f ∘ (j ∘ k)) < ENNReal.ofReal (2 * (Δ₁ + Δ₂)) := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal (c₂' + δj + c₁')) (ec0Dist_le_of_forall fun y ↦ ?_)
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
    simp only [Function.comp_apply]
    have ht := dist_triangle (j (k (g y))) (j (r (k y))) (f (j (k y)))
    have hj_step := (abs_le.mp (hδj (k (g y)) (r (k y)))).2
    have h2 : dist (k (g y)) (r (k y)) ≤ c₂' := hc₂' y
    have h1 : dist (j (r (k y))) (f (j (k y))) ≤ c₁' := hc₁' (k y)
    linarith
  have hj_comp : IsGHApprox (2 * (Δ₁ + Δ₂)) (j ∘ k) :=
    add_comm Δ₂ Δ₁ ▸ comp_isGHApprox_two_mul_add hk hj
  have hle : c0GHDist f g ≤ 2 * (Δ₁ + Δ₂) := csInf_le ⟨0, fun _ hε ↦ hε.1.le⟩
    ⟨by positivity, l ∘ i, j ∘ k, comp_isGHApprox_two_mul_add hi hl, hj_comp, hgli, hjkg⟩
  linarith

/-- On nonempty compact metric spaces `X, Y` with `Continuous g`, `c0GHDist f g = 0` holds if and
only if `f` and `g` are isometrically conjugate (`AreIsometricallyConjugate f g`). -/
theorem c0GHDist_eq_zero_iff_areIsometricallyConjugate {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    {f : X → X} {g : Y → Y} (hg : Continuous g) :
    c0GHDist f g = 0 ↔ AreIsometricallyConjugate f g := by
  refine ⟨fun h0 ↦ ?_, c0GHDist_eq_zero_of_areIsometricallyConjugate⟩
  have hex : ∀ k : ℕ, ∃ (ε : ℝ) (i : X → Y), 0 < ε ∧ ε < 1 / (k + 1 : ℝ) ∧
      IsGHApprox ε i ∧ ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε := fun k ↦ by
    have hlt : sInf (c0GHAdmissibleSet f g) < 1 / (k + 1 : ℝ) := by
      change c0GHDist f g < _; rw [h0]; positivity
    obtain ⟨ε, ⟨hε0, i, _, hi, _, hgi, _⟩, hεlt⟩ :=
      exists_lt_of_csInf_lt (c0GHAdmissibleSet_nonempty f g) hlt
    exact ⟨ε, i, hε0, hεlt, hi, hgi⟩
  choose ε iSeq hε0 hεlt hi hgi using hex
  have hlim : Tendsto ε atTop (𝓝 0) := squeeze_zero (fun k ↦ (hε0 k).le) (fun k ↦ (hεlt k).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  let a : ℕ → X := TopologicalSpace.denseSeq X
  have ha_dense : Dense (range a) := TopologicalSpace.denseRange_denseSeq X
  obtain ⟨b, -, φ, hφ_mono, hφ_lim⟩ := IsCompact.tendsto_subseq
    (isCompact_univ : IsCompact (univ : Set (ℕ → Y))) fun k ↦ mem_univ (fun n ↦ iSeq k (a n))
  have hb_lim : ∀ n, Tendsto (fun k ↦ iSeq (φ k) (a n)) atTop (𝓝 (b n)) :=
    tendsto_pi_nhds.mp hφ_lim
  have hb_dist : ∀ m n, dist (b m) (b n) = dist (a m) (a n) := fun m n ↦
    tendsto_nhds_unique ((hb_lim m).dist (hb_lim n)) <| Metric.tendsto_nhds.mpr fun δ hδ ↦
      ((tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 δ hδ).mono fun k hk ↦ by
        rw [Real.dist_eq]
        exact (abs_dist_sub_le_of_edistortion_le (hε0 (φ k)).le
          (isGHApprox_iff.mp (hi (φ k))).2.1.le (a m) (a n)).trans_lt hk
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
  have hpt_lim : ∀ x : X, Tendsto (fun k ↦ iSeq (φ k) x) atTop (𝓝 (ι x)) := fun x ↦ by
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := Metric.mem_closure_iff.mp (ha_dense x) (δ / 4) (by positivity)
    have hev1 : ∀ᶠ k in atTop, ε (φ k) < δ / 4 :=
      (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 (δ / 4) (by positivity)
    have hev2 : ∀ᶠ k in atTop, dist (iSeq (φ k) (a n)) (ι (a n)) < δ / 4 := by
      rw [hι_on n]; exact Metric.tendsto_nhds.mp (hb_lim n) (δ / 4) (by positivity)
    refine (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ ?_
    have hdf := (abs_le.mp (abs_dist_sub_le_of_edistortion_le (hε0 (φ k)).le
      (isGHApprox_iff.mp (hi (φ k))).2.1.le x (a n))).2
    have htri := dist_triangle4 (iSeq (φ k) x) (iSeq (φ k) (a n)) (ι (a n)) (ι x)
    rw [hι_isom.dist_eq (a n) x, dist_comm (a n) x] at htri
    linarith
  have hι_surj : Function.Surjective ι := fun y ↦ by
    have hex_x : ∀ k : ℕ, ∃ x : X, dist y (iSeq (φ k) x) < ε (φ k) := fun k ↦ by
      obtain ⟨_, ⟨x, rfl⟩, hyx⟩ := mem_epsTube_iff.mp
        ((isGHApprox_iff.mp (hi (φ k))).2.2 ▸ mem_univ y)
      exact ⟨x, hyx⟩
    choose xk hxk using hex_x
    obtain ⟨x, -, ψ, hψ_mono, hψ_lim⟩ :=
      IsCompact.tendsto_subseq (isCompact_univ : IsCompact (univ : Set X)) fun k ↦ mem_univ (xk k)
    refine ⟨x, tendsto_nhds_unique (f := fun m ↦ iSeq (φ (ψ m)) (xk (ψ m))) (l := atTop) ?_ ?_⟩
    · refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      have hev_x : ∀ᶠ m in atTop, dist (xk (ψ m)) x < δ / 3 :=
        Metric.tendsto_nhds.mp hψ_lim (δ / 3) (by positivity)
      have hev_ix : ∀ᶠ m in atTop, dist (iSeq (φ (ψ m)) x) (ι x) < δ / 3 :=
        Metric.tendsto_nhds.mp ((hpt_lim x).comp hψ_mono.tendsto_atTop) (δ / 3) (by positivity)
      have hev_ε : ∀ᶠ m in atTop, ε (φ (ψ m)) < δ / 3 :=
        (tendsto_order.mp (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).2
          (δ / 3) (by positivity)
      refine (hev_x.and (hev_ix.and hev_ε)).mono fun m ⟨hmx, hmix, hmε⟩ ↦ ?_
      have hdf := (abs_le.mp (abs_dist_sub_le_of_edistortion_le (hε0 (φ (ψ m))).le
        (isGHApprox_iff.mp (hi (φ (ψ m)))).2.1.le (xk (ψ m)) x)).2
      linarith [dist_triangle (iSeq (φ (ψ m)) (xk (ψ m))) (iSeq (φ (ψ m)) x) (ι x)]
    · refine Metric.tendsto_nhds.mpr fun δ hδ ↦
        ((tendsto_order.mp (hlim.comp (hφ_mono.comp hψ_mono).tendsto_atTop)).2 δ hδ).mono
          fun m hm ↦ dist_comm y _ ▸ (hxk (ψ m)).trans hm
  let e : X ≃ᵢ Y :=
    { toEquiv := Equiv.ofBijective ι ⟨hι_isom.injective, hι_surj⟩, isometry_toFun := hι_isom }
  refine areIsometricallyConjugate_iff.mpr ⟨e, fun x ↦ ?_⟩
  change ι (f x) = g (ι x)
  refine tendsto_nhds_unique (f := fun k ↦ g (iSeq (φ k) x)) (l := atTop) ?_
    ((hg.tendsto (ι x)).comp (hpt_lim x))
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  have hev1 : ∀ᶠ k in atTop, ε (φ k) < δ / 2 :=
    (tendsto_order.mp (hlim.comp hφ_mono.tendsto_atTop)).2 (δ / 2) (by positivity)
  have hev2 : ∀ᶠ k in atTop, dist (iSeq (φ k) (f x)) (ι (f x)) < δ / 2 :=
    Metric.tendsto_nhds.mp (hpt_lim (f x)) (δ / 2) (by positivity)
  refine (hev1.and hev2).mono fun k ⟨hk1, hk2⟩ ↦ ?_
  have hgi_x := dist_le_of_ec0Dist_le (hε0 (φ k)).le (hgi (φ k)).le x
  simp only [Function.comp_apply] at hgi_x
  linarith [dist_triangle (g (iSeq (φ k) x)) (iSeq (φ k) (f x)) (ι (f x))]

private theorem isometry_iterate {X : Type*} [PseudoMetricSpace X] {f : X → X} (hf : Isometry f) :
    ∀ k : ℕ, Isometry (f^[k])
  | 0 => isometry_id
  | k + 1 => (isometry_iterate hf k).comp hf

private theorem iterate_succ_mem_range {X : Type*} (f : X → X) :
    ∀ (k : ℕ) (z : X), f^[k + 1] z ∈ range f
  | 0, z => ⟨z, rfl⟩
  | k + 1, z => iterate_succ_mem_range f k (f z)

private theorem isometry_surjective_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    {f : X → X} (hf : Isometry f) : Function.Surjective f := by
  intro y
  by_contra hy
  obtain ⟨r, hr0, hball⟩ :=
    Metric.isOpen_iff.mp (isCompact_range hf.continuous).isClosed.isOpen_compl y hy
  have hfar : ∀ z ∈ range f, r ≤ dist y z := fun z hz ↦
    not_lt.mp fun hlt ↦ hball (Metric.mem_ball.mpr (dist_comm y z ▸ hlt)) hz
  let u : ℕ → X := fun k ↦ f^[k] y
  obtain ⟨z, -, φ, hφ_mono, hφ_lim⟩ :=
    IsCompact.tendsto_subseq (isCompact_univ : IsCompact (univ : Set X)) fun k ↦ mem_univ (u k)
  have hev : ∀ᶠ m in atTop, dist (u (φ m)) z < r / 2 :=
    Metric.tendsto_nhds.mp hφ_lim (r / 2) (by positivity)
  obtain ⟨m, hm1, hm2⟩ := (hev.and ((tendsto_add_atTop_nat 1).eventually hev)).exists
  have hclose : dist (u (φ m)) (u (φ (m + 1))) < r := by
    have ht := dist_triangle (u (φ m)) z (u (φ (m + 1)))
    rw [dist_comm z (u (φ (m + 1)))] at ht; linarith
  have hlt_φ : φ m < φ (m + 1) := hφ_mono (lt_add_one m)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt_φ)
  have hadd : φ (m + 1) = φ m + (d + 1) := by omega
  have hdist_eq : dist (u (φ m)) (u (φ (m + 1))) = dist y (f^[d + 1] y) := by
    dsimp only [u]
    rw [hadd, Function.iterate_add_apply, (isometry_iterate hf (φ m)).dist_eq]
  linarith [hfar (f^[d + 1] y) (iterate_succ_mem_range f d y)]

/-- If `X` is a nonempty compact metric space, `(Yn n)` is a sequence of nonempty bounded
pseudometric spaces with self-isometries `gn n : Yn n → Yn n`, and `c0GHDist f (gn n) → 0`, then
`f : X → X` is a surjective isometry. -/
theorem isometry_and_surjective_of_tendsto_c0GHDist_zero {X : Type*} {Yn : ℕ → Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X]
    [∀ n, PseudoMetricSpace (Yn n)] [∀ n, BoundedSpace (Yn n)] [∀ n, Nonempty (Yn n)]
    {f : X → X} {gn : ∀ n, Yn n → Yn n} (hgn : ∀ n, Isometry (gn n))
    (hlim : Tendsto (fun n ↦ c0GHDist f (gn n)) atTop (𝓝 0)) :
    Isometry f ∧ Function.Surjective f := by
  have hf : Isometry f := Isometry.of_dist_eq fun x x' ↦ by
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    obtain ⟨n, hn⟩ := ((tendsto_order.mp hlim).2 (ε / 4) (by positivity)).exists
    obtain ⟨δ, ⟨hδ0, i, _, hi, _, hgi, _⟩, hδlt⟩ :=
      exists_lt_of_csInf_lt (c0GHAdmissibleSet_nonempty f (gn n)) hn
    have hi_dis := (isGHApprox_iff.mp hi).2.1
    have hx := dist_le_of_ec0Dist_le hδ0.le hgi.le x
    have hx' := dist_le_of_ec0Dist_le hδ0.le hgi.le x'
    simp only [Function.comp_apply] at hx hx'
    have hd1 := abs_le.mp (abs_dist_sub_le_of_edistortion_le hδ0.le hi_dis.le x x')
    have hd2 := abs_le.mp (abs_dist_sub_le_of_edistortion_le hδ0.le hi_dis.le (f x) (f x'))
    have hisom : dist (gn n (i x)) (gn n (i x')) = dist (i x) (i x') := (hgn n).dist_eq _ _
    have ht1 := dist_triangle4 (i (f x)) (gn n (i x)) (gn n (i x')) (i (f x'))
    have ht2 := dist_triangle4 (gn n (i x)) (i (f x)) (i (f x')) (gn n (i x'))
    rw [dist_comm (i (f x)) (gn n (i x)), hisom] at ht1
    rw [dist_comm (i (f x')) (gn n (i x')), hisom] at ht2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨hf, isometry_surjective_of_compactSpace hf⟩

end Papers.arxiv_2204_06649
