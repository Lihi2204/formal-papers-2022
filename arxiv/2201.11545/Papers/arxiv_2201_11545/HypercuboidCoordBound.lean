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

public import Papers.arxiv_2201_11545.BoxTilingAPI
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Coordinate Bounds for Rectangle and Hypercuboid Tilings

Formalization of the interior hyperplane covering and coordinate-count estimates for tilings of
rectangles and higher-dimensional axis-parallel hypercuboids from `arXiv:2201.11545`, together
with the Lebesgue-volume side-length ratio bound for hypercube tilings. All results are proved
under standard Lean axioms.

## Main declarations

- `boxCoords`, `boxCoords_def`, `mem_boxCoords`: Finite set of `i`-th coordinates of vertices of
  tiles in a `BoxIntegral.Prepartition`.
- `hypercuboid_tiling_interior_hyperplanes`: Covers the interior boundary union of a `d`-dimensional
  hypercuboid tiling by at most `n - 1` coordinate hyperplanes (`l:JoseStrongEstimate` (i),
  via minimal points of equivalence classes of interior faces and the cross-section argument
  `fig:cross-section`).
- `hypercuboid_tiling_coord_pair_bound`: Existence of distinct coordinates `i ≠ j` whose combined
  tile-coordinate counts are at most `2 * (n - 1) / d + 4` (`l:JoseStrongEstimate` (ii)).
- `hypercuboid_tiling_coord_pair_le_n_add_three`: Sharp `n + 3` coordinate-pair bound for any
  distinct axes `i ≠ j` in dimension `d ≥ 2`.
- `rectangle_tiling_coord_sum_le`: Planar specialization `l:coordvaluesforrectangles` (`n + 3`).
- `hypercuboid_longest_le_card_mul_shortest`: For a hypercube tiling of a hypercuboid with `n`
  tiles, every side length is at most `n` times every other side length (used in
  `h:hypercubesbound`).

## Source correspondence

- Lemma `l:coordvaluesforrectangles` (Section 4, `main.tex:810-818`).
- Lemma `l:JoseStrongEstimate` and Figure `fig:cross-section` (Section 4, `main.tex:862-958`).
- Side-length ratio bound in `h:hypercubesbound` and following remark (`main.tex:1261-1267`).
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-! ### Tile Coordinate Sets -/

/-- The finite set of all `i`-th coordinates of the vertices of tiles in `π`. -/
noncomputable def boxCoords {d : ℕ} {C : Box (Fin d)} (π : Prepartition C)
    (i : Fin d) : Finset ℝ := by
  classical
  exact π.boxes.biUnion (fun B ↦ {B.lower i, B.upper i})

theorem boxCoords_def {d : ℕ} {C : Box (Fin d)} (π : Prepartition C) (i : Fin d)
    [DecidableEq ℝ] :
    boxCoords π i = π.boxes.biUnion (fun B ↦ {B.lower i, B.upper i}) := by
  classical
  ext x
  simp [boxCoords]

@[simp]
theorem mem_boxCoords {d : ℕ} {C : Box (Fin d)} {π : Prepartition C} {i : Fin d} {x : ℝ} :
    x ∈ boxCoords π i ↔ ∃ B ∈ π.boxes, x = B.lower i ∨ x = B.upper i := by
  classical
  simp [boxCoords]

/-! ### Interior Faces and Equivalence Classes for `l:JoseStrongEstimate` -/

private structure BoxFace (d : ℕ) where
  box : Box (Fin d)
  isUpper : Bool
  axis : Fin d

private def BoxFace.coord {d : ℕ} (f : BoxFace d) : ℝ :=
  if f.isUpper then f.box.upper f.axis else f.box.lower f.axis

private def BoxFace.toSet {d : ℕ} (f : BoxFace d) : Set (Fin d → ℝ) :=
  {x | x f.axis = f.coord ∧ ∀ k ≠ f.axis, f.box.lower k ≤ x k ∧ x k ≤ f.box.upper k}

private def BoxFace.lowerVertex {d : ℕ} (f : BoxFace d) : Fin d → ℝ :=
  Function.update f.box.lower f.axis f.coord

private theorem BoxFace.lowerVertex_mem {d : ℕ} (f : BoxFace d) : f.lowerVertex ∈ f.toSet := by
  refine ⟨Function.update_self _ _ _, fun k hk ↦ ?_⟩
  rw [BoxFace.lowerVertex, Function.update_of_ne hk]
  exact ⟨le_rfl, (f.box.lower_lt_upper k).le⟩

private theorem BoxFace.lowerVertex_le {d : ℕ} {f : BoxFace d} {x : Fin d → ℝ}
    (hx : x ∈ f.toSet) : f.lowerVertex ≤ x := by
  intro k
  by_cases hk : k = f.axis
  · subst hk; rw [BoxFace.lowerVertex, Function.update_self, hx.1]
  · rw [BoxFace.lowerVertex, Function.update_of_ne hk]; exact (hx.2 k hk).1

private def BoxFace.isInterior {d : ℕ} (C : Box (Fin d)) (f : BoxFace d) : Prop :=
  C.lower f.axis < f.coord ∧ f.coord < C.upper f.axis

private noncomputable def intFaces {d : ℕ} {C : Box (Fin d)} (π : Prepartition C) :
    Finset (BoxFace d) := by
  classical
  exact (π.boxes.biUnion fun B ↦
    (({false, true} : Finset Bool).biUnion fun u ↦
      (Finset.univ : Finset (Fin d)).image fun i ↦ (⟨B, u, i⟩ : BoxFace d))).filter
    (fun f ↦ f.isInterior C)

private theorem mem_intFaces {d : ℕ} {C : Box (Fin d)} {π : Prepartition C} {f : BoxFace d} :
    f ∈ intFaces π ↔ f.box ∈ π.boxes ∧ f.isInterior C := by
  classical
  simp only [intFaces, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨B, hB, u, _, i, rfl⟩, hint⟩; exact ⟨hB, hint⟩
  · rintro ⟨hB, hint⟩
    refine ⟨⟨f.box, hB, f.isUpper, ?_, f.axis, ?_⟩, hint⟩
    · cases f.isUpper <;> simp
    · cases f; rfl

private def intFaceAdj {d : ℕ} {C : Box (Fin d)} (π : Prepartition C)
    (f₁ f₂ : BoxFace d) : Prop :=
  f₁ ∈ intFaces π ∧ f₂ ∈ intFaces π ∧ f₁.axis = f₂.axis ∧ (f₁.toSet ∩ f₂.toSet).Nonempty

private theorem eqvGen_intFaceAdj_axis {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {f₁ f₂ : BoxFace d} (h : Relation.EqvGen (intFaceAdj π) f₁ f₂) :
    f₁.axis = f₂.axis := by
  induction h with
  | rel _ _ hrel => exact hrel.2.2.1
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem eqvGen_intFaceAdj_coord {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {f₁ f₂ : BoxFace d} (h : Relation.EqvGen (intFaceAdj π) f₁ f₂) :
    f₁.coord = f₂.coord := by
  induction h with
  | rel _ _ hrel =>
    rcases hrel.2.2.2 with ⟨x, hxa, hxb⟩
    rw [← hxa.1, hrel.2.2.1, hxb.1]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private noncomputable def faceClass {d : ℕ} {C : Box (Fin d)} (π : Prepartition C)
    (f : BoxFace d) : Finset (BoxFace d) := by
  classical
  exact (intFaces π).filter (Relation.EqvGen (intFaceAdj π) f)

private theorem mem_faceClass_self {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {f : BoxFace d} (hf : f ∈ intFaces π) : f ∈ faceClass π f := by
  classical
  exact Finset.mem_filter.mpr ⟨hf, Relation.EqvGen.refl f⟩

private theorem mem_faceClass_iff {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {f g : BoxFace d} :
    g ∈ faceClass π f ↔ g ∈ intFaces π ∧ Relation.EqvGen (intFaceAdj π) f g := by
  classical
  exact Finset.mem_filter

private theorem faceClass_subset {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    (f : BoxFace d) : faceClass π f ⊆ intFaces π := by
  classical
  exact Finset.filter_subset _ _

private theorem faceClass_eq_of_eqvGen {d : ℕ} {C : Box (Fin d)} {π : Prepartition C}
    {f₁ f₂ : BoxFace d} (h : Relation.EqvGen (intFaceAdj π) f₁ f₂) :
    faceClass π f₁ = faceClass π f₂ := by
  ext g
  simp only [mem_faceClass_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hg ↦ Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h) hg,
     fun hg ↦ Relation.EqvGen.trans _ _ _ h hg⟩

private noncomputable def classMinFace {d : ℕ} (S : Finset (BoxFace d))
    (hS : S.Nonempty) : BoxFace d := by
  classical
  exact (Finset.exists_min_image S (fun f ↦ ∑ k : Fin d, f.lowerVertex k) hS).choose

private theorem classMinFace_mem {d : ℕ} {S : Finset (BoxFace d)} (hS : S.Nonempty) :
    classMinFace S hS ∈ S := by
  classical
  exact (Finset.exists_min_image S (fun f ↦ ∑ k : Fin d, f.lowerVertex k) hS).choose_spec.1

private theorem classMinFace_minimal {d : ℕ} {S : Finset (BoxFace d)} (hS : S.Nonempty)
    {f : BoxFace d} (hf : f ∈ S) {x : Fin d → ℝ} (hx : x ∈ f.toSet) :
    ¬ x < (classMinFace S hS).lowerVertex := by
  classical
  intro hlt
  have hmin := (Finset.exists_min_image S (fun g ↦ ∑ k : Fin d, g.lowerVertex k)
    hS).choose_spec.2 f hf
  have hle : f.lowerVertex ≤ (classMinFace S hS).lowerVertex :=
    (BoxFace.lowerVertex_le hx).trans hlt.le
  obtain ⟨_, k₀, hk₀⟩ := Pi.lt_def.mp ((BoxFace.lowerVertex_le hx).trans_lt hlt)
  have hsum : ∑ k : Fin d, f.lowerVertex k < ∑ k : Fin d, (classMinFace S hS).lowerVertex k :=
    Finset.sum_lt_sum (fun k _ ↦ hle k) ⟨k₀, Finset.mem_univ k₀, hk₀⟩
  exact hsum.not_ge hmin

private noncomputable def classMinPt {d : ℕ} (S : Finset (BoxFace d)) : Fin d → ℝ :=
  if hS : S.Nonempty then (classMinFace S hS).lowerVertex else 0

private theorem classMinPt_mem_Icc_and_lt_upper {d : ℕ} {C : Box (Fin d)}
    {π : Prepartition C} {S : Finset (BoxFace d)} (hS : S.Nonempty)
    (hsub : S ⊆ intFaces π) (k : Fin d) :
    C.lower k ≤ classMinPt S k ∧ classMinPt S k < C.upper k := by
  have hf₀ : classMinFace S hS ∈ intFaces π := hsub (classMinFace_mem hS)
  rcases mem_intFaces.mp hf₀ with ⟨hB, hint⟩
  have hbounds := Box.le_iff_bounds.mp (π.le_of_mem hB)
  rw [classMinPt, dite_eq_left hS]
  by_cases hk : k = (classMinFace S hS).axis
  · subst hk; simp only [BoxFace.lowerVertex, Function.update_self]; exact ⟨hint.1.le, hint.2⟩
  · simp only [BoxFace.lowerVertex, Function.update_of_ne hk]
    exact ⟨hbounds.1 k, ((classMinFace S hS).box.lower_lt_upper k).trans_le (hbounds.2 k)⟩

private theorem box_Ioo_inter_nonempty {d : ℕ} {B₁ B₂ : Box (Fin d)}
    (h : ∀ k, max (B₁.lower k) (B₂.lower k) < min (B₁.upper k) (B₂.upper k)) :
    (Box.Ioo B₁ ∩ Box.Ioo B₂).Nonempty := by
  refine ⟨fun k ↦ (max (B₁.lower k) (B₂.lower k) + min (B₁.upper k) (B₂.upper k)) / 2,
    fun k _ ↦ ⟨?_, ?_⟩, fun k _ ↦ ⟨?_, ?_⟩⟩
  · have := le_max_left (B₁.lower k) (B₂.lower k); have := h k; dsimp only; linarith
  · have := min_le_left (B₁.upper k) (B₂.upper k); have := h k; dsimp only; linarith
  · have := le_max_right (B₁.lower k) (B₂.lower k); have := h k; dsimp only; linarith
  · have := min_le_right (B₁.upper k) (B₂.upper k); have := h k; dsimp only; linarith

private theorem exists_box_infinitely_often {d : ℕ} {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) (q : ℕ → Fin d → ℝ)
    (hq : ∀ n, q n ∈ C) :
    ∃ B ∈ π.boxes, ({n : ℕ | q n ∈ B} : Set ℕ).Infinite := by
  classical
  choose B hB_mem hqB using fun n ↦ hπ (q n) (hq n)
  obtain ⟨⟨B₀, hB₀_mem⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨B n, hB_mem n⟩ : π.boxes))
  refine ⟨B₀, hB₀_mem, (Set.infinite_coe_iff.mp hinf).mono fun n hn ↦ ?_⟩
  have heq : B n = B₀ := congr_arg Subtype.val hn
  exact heq ▸ hqB n

private theorem le_of_le_add_div_inf {a b δ : ℝ} (hδ : 0 < δ)
    (h : ({n : ℕ | a ≤ b + δ / (n + 1 : ℝ)} : Set ℕ).Infinite) : a ≤ b := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < a - b := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (δ / (a - b))
  obtain ⟨n, hn_mem, hn_gt⟩ := h.exists_gt N
  have hn_le : a ≤ b + δ / (n + 1 : ℝ) := hn_mem
  have hden : (N : ℝ) < (n + 1 : ℝ) := by
    have : (N : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn_gt; linarith
  have hdiv : δ / (n + 1 : ℝ) < a - b := by
    rw [div_lt_iff₀ (by positivity)]
    have hN' : δ < (N : ℝ) * (a - b) := (div_lt_iff₀ hpos).mp hN
    nlinarith
  linarith

private theorem exists_box_lower_eq_classMinPt {d : ℕ} (hd : 0 < d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) {f₀ : BoxFace d}
    (hf₀ : f₀ ∈ intFaces π) :
    ∃ B ∈ π.boxes, B.lower = classMinPt (faceClass π f₀) := by
  set S := faceClass π f₀
  have hS : S.Nonempty := ⟨f₀, mem_faceClass_self hf₀⟩
  let g := classMinFace S hS
  have hg_mem : g ∈ S := classMinFace_mem hS
  have hg_int : g ∈ intFaces π := faceClass_subset f₀ hg_mem
  have hp_eq : classMinPt S = g.lowerVertex := by simp [classMinPt, dite_eq_left hS, g]
  set p := classMinPt S
  have hp_bounds : ∀ k, C.lower k ≤ p k ∧ p k < C.upper k :=
    classMinPt_mem_Icc_and_lt_upper hS (faceClass_subset f₀)
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let m : ℝ := Finset.univ.inf' huniv (fun k ↦ C.upper k - p k)
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]; intro k _; exact sub_pos.mpr (hp_bounds k).2
  let δ : ℝ := m / 2
  have hδ : 0 < δ := by positivity
  have hδ_eq : δ = m / 2 := rfl
  let q : ℕ → Fin d → ℝ := fun n k ↦ p k + δ / (n + 1 : ℝ)
  have hq : ∀ n, q n ∈ C := fun n k ↦ by
    have hmk : m ≤ C.upper k - p k := Finset.inf'_le _ (Finset.mem_univ k)
    have hdiv_pos : 0 < δ / (n + 1 : ℝ) := by positivity
    have hdiv_le : δ / (n + 1 : ℝ) ≤ δ := div_le_self hδ.le (by linarith)
    exact ⟨lt_of_le_of_lt (hp_bounds k).1 (by linarith),
      by change p k + δ / (n + 1 : ℝ) ≤ C.upper k; linarith [hmk, hm_pos, hδ_eq]⟩
  obtain ⟨B, hB_mem, hB_inf⟩ := exists_box_infinitely_often hπ q hq
  have hB_lower : ∀ k, B.lower k ≤ p k := fun k ↦
    le_of_le_add_div_inf hδ (hB_inf.mono fun n hn ↦ (hn k).1.le)
  have hp_lt_upper : ∀ k, p k < B.upper k := fun k ↦ by
    obtain ⟨n, hn⟩ := hB_inf.nonempty
    have hdiv_pos : 0 < δ / (n + 1 : ℝ) := by positivity
    have hle : p k + δ / (n + 1 : ℝ) ≤ B.upper k := (hn k).2
    linarith
  have hB_lower_axis : B.lower g.axis = p g.axis := by
    refine le_antisymm (hB_lower g.axis) ?_
    by_contra hlt
    push Not at hlt
    have hp_ax : p g.axis = g.coord := by rw [hp_eq, BoxFace.lowerVertex, Function.update_self]
    have hdisj : B ≠ g.box := by
      intro heq; subst heq
      cases hu : g.isUpper
      · simp [BoxFace.coord, hu] at hp_ax; linarith
      · have := hp_lt_upper g.axis; simp [BoxFace.coord, hu] at hp_ax; linarith
    have hIoo_ne : (Box.Ioo B ∩ Box.Ioo g.box).Nonempty := by
      refine box_Ioo_inter_nonempty fun k ↦ ?_
      simp only [lt_min_iff, max_lt_iff]
      by_cases hk : k = g.axis
      · subst hk
        have h1 := g.box.lower_lt_upper g.axis; have h2 := hp_lt_upper g.axis
        cases hu : g.isUpper
        · have hgl : g.box.lower g.axis = p g.axis := by rw [hp_ax]; simp [BoxFace.coord, hu]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        · have hgu : g.box.upper g.axis = p g.axis := by rw [hp_ax]; simp [BoxFace.coord, hu]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · have hgl : g.box.lower k = p k := by
          rw [hp_eq, BoxFace.lowerVertex, Function.update_of_ne hk]
        have := g.box.lower_lt_upper k; have := hB_lower k; have := hp_lt_upper k
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hIoo_ne)
      (box_disjoint_coe_iff_disjoint_Ioo.mp
        (π.disjoint_coe_of_mem hB_mem (mem_intFaces.mp hg_int).1 hdisj))
  let fB : BoxFace d := ⟨B, false, g.axis⟩
  have hfB_coord : fB.coord = g.coord := by
    have hp_ax : p g.axis = g.coord := by rw [hp_eq, BoxFace.lowerVertex, Function.update_self]
    simp [fB, BoxFace.coord, hB_lower_axis, hp_ax]
  have hfB_int : fB ∈ intFaces π :=
    mem_intFaces.mpr ⟨hB_mem, by simpa [BoxFace.isInterior, fB, hfB_coord] using
      (mem_intFaces.mp hg_int).2⟩
  have hp_in_fB : p ∈ fB.toSet :=
    ⟨by simp [fB, BoxFace.coord, hB_lower_axis], fun k _ ↦ ⟨hB_lower k, (hp_lt_upper k).le⟩⟩
  have hadj : intFaceAdj π g fB :=
    ⟨hg_int, hfB_int, rfl, ⟨p, by rw [hp_eq]; exact g.lowerVertex_mem, hp_in_fB⟩⟩
  have hfB_in_S : fB ∈ S := mem_faceClass_iff.mpr
    ⟨hfB_int, Relation.EqvGen.trans _ _ _ (mem_faceClass_iff.mp hg_mem).2
      (Relation.EqvGen.rel _ _ hadj)⟩
  have hB_in_fB : B.lower ∈ fB.toSet := ⟨rfl, fun k _ ↦ ⟨le_rfl, (B.lower_lt_upper k).le⟩⟩
  have hnot_lt : ¬ B.lower < p := by rw [hp_eq]; exact classMinFace_minimal hS hfB_in_S hB_in_fB
  refine ⟨B, hB_mem, le_antisymm hB_lower ?_⟩
  by_contra hnot_le
  rw [Pi.le_def] at hnot_le; push Not at hnot_le
  obtain ⟨k₀, hk₀⟩ := hnot_le
  exact hnot_lt (Pi.lt_def.mpr ⟨hB_lower, k₀, hk₀⟩)

private theorem classMinPt_inj {d : ℕ} (hd : 0 < d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition)
    {f₁₀ f₂₀ : BoxFace d} (hf₁₀ : f₁₀ ∈ intFaces π) (hf₂₀ : f₂₀ ∈ intFaces π)
    (hp_eq : classMinPt (faceClass π f₁₀) = classMinPt (faceClass π f₂₀)) :
    faceClass π f₁₀ = faceClass π f₂₀ := by
  set S₁ := faceClass π f₁₀
  set S₂ := faceClass π f₂₀
  by_contra hne
  have hS₁_ne : S₁.Nonempty := ⟨f₁₀, mem_faceClass_self hf₁₀⟩
  have hS₂_ne : S₂.Nonempty := ⟨f₂₀, mem_faceClass_self hf₂₀⟩
  let f₁ := classMinFace S₁ hS₁_ne
  let f₂ := classMinFace S₂ hS₂_ne
  have hf₁_mem : f₁ ∈ S₁ := classMinFace_mem hS₁_ne
  have hf₂_mem : f₂ ∈ S₂ := classMinFace_mem hS₂_ne
  have hf₁_int : f₁ ∈ intFaces π := faceClass_subset f₁₀ hf₁_mem
  have hf₂_int : f₂ ∈ intFaces π := faceClass_subset f₂₀ hf₂_mem
  set p := classMinPt S₁
  have hp₁ : p = f₁.lowerVertex := by simp [p, classMinPt, dite_eq_left hS₁_ne, f₁]
  have hp₂ : p = f₂.lowerVertex := by rw [hp_eq]; simp [classMinPt, dite_eq_left hS₂_ne, f₂]
  have hp_in_f₁ : p ∈ f₁.toSet := by rw [hp₁]; exact f₁.lowerVertex_mem
  have hp_in_f₂ : p ∈ f₂.toSet := by rw [hp₂]; exact f₂.lowerVertex_mem
  let i := f₁.axis
  let i' := f₂.axis
  have hii' : i ≠ i' := fun hax ↦ by
    have hadj : intFaceAdj π f₁ f₂ := ⟨hf₁_int, hf₂_int, hax, ⟨p, hp_in_f₁, hp_in_f₂⟩⟩
    exact hne (faceClass_eq_of_eqvGen (Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.trans _ _ _ (mem_faceClass_iff.mp hf₁_mem).2
        (Relation.EqvGen.rel _ _ hadj))
      (Relation.EqvGen.symm _ _ (mem_faceClass_iff.mp hf₂_mem).2)))
  obtain ⟨B, hB_mem, hB_lo_eq⟩ := exists_box_lower_eq_classMinPt hd hπ hf₁₀
  have hB_lo : B.lower = p := hB_lo_eq
  have hp_bounds : ∀ k, C.lower k ≤ p k ∧ p k < C.upper k :=
    classMinPt_mem_Icc_and_lt_upper hS₁_ne (faceClass_subset f₁₀)
  have hp_i_gt : C.lower i < p i := by
    rw [hp₁, BoxFace.lowerVertex, Function.update_self]
    exact (mem_intFaces.mp hf₁_int).2.1
  let δ₀ : ℝ := (p i - C.lower i) / 2
  have hδ₀_eq : δ₀ = (p i - C.lower i) / 2 := rfl
  have hδ₀ : 0 < δ₀ := by linarith
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let m₀ : ℝ := Finset.univ.inf' huniv (fun k ↦ C.upper k - p k)
  have hm₀ : 0 < m₀ := by
    rw [Finset.lt_inf'_iff]; intro k _; exact sub_pos.mpr (hp_bounds k).2
  let ε₀ : ℝ := m₀ / 2
  have hε₀ : 0 < ε₀ := by positivity
  have hε₀_eq : ε₀ = m₀ / 2 := rfl
  have hstep1 : ∀ n : ℕ, ∃ B' ∈ π.boxes,
      B'.lower i < p i - δ₀ / (n + 1 : ℝ) ∧ p i - δ₀ / (n + 1 : ℝ) ≤ B'.upper i ∧
        ∀ k ≠ i, B'.lower k ≤ p k ∧ p k < B'.upper k := by
    intro n
    let q : ℕ → Fin d → ℝ := fun m ↦
      Function.update (fun k ↦ p k + ε₀ / (m + 1 : ℝ)) i (p i - δ₀ / (n + 1 : ℝ))
    have hq : ∀ m, q m ∈ C := fun m k ↦ by
      by_cases hk : k = i
      · subst hk; simp only [q, Function.update_self]
        have : 0 < δ₀ / (n + 1 : ℝ) := by positivity
        have : δ₀ / (n + 1 : ℝ) ≤ δ₀ := div_le_self hδ₀.le (by linarith)
        exact ⟨by linarith [hδ₀_eq], by linarith [(hp_bounds i).2]⟩
      · simp only [q, Function.update_of_ne hk]
        have hmk : m₀ ≤ C.upper k - p k := Finset.inf'_le _ (Finset.mem_univ k)
        have : 0 < ε₀ / (m + 1 : ℝ) := by positivity
        have : ε₀ / (m + 1 : ℝ) ≤ ε₀ := div_le_self hε₀.le (by linarith)
        exact ⟨lt_of_le_of_lt (hp_bounds k).1 (by linarith),
          by change p k + ε₀ / (m + 1 : ℝ) ≤ C.upper k; linarith [hmk, hm₀, hε₀_eq]⟩
    obtain ⟨B', hB'_mem, hB'_inf⟩ := exists_box_infinitely_often hπ q hq
    refine ⟨B', hB'_mem, ?_, ?_, fun k hk ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨m, hm⟩ := hB'_inf.nonempty; simpa [q] using (hm i).1
    · obtain ⟨m, hm⟩ := hB'_inf.nonempty; simpa [q] using (hm i).2
    · refine le_of_le_add_div_inf hε₀ (hB'_inf.mono fun m hm ↦ ?_)
      simpa [q, hk] using (hm k).1.le
    · obtain ⟨m, hm⟩ := hB'_inf.nonempty
      have : 0 < ε₀ / (m + 1 : ℝ) := by positivity
      have h2 := (hm k).2; simp only [q, Function.update_of_ne hk] at h2; linarith
  choose Bn hBn_mem hBn_lt hBn_le hBn_other using hstep1
  obtain ⟨⟨B', hB'_mem⟩, hinf⟩ :=
    Finite.exists_infinite_fiber (fun n : ℕ ↦ (⟨Bn n, hBn_mem n⟩ : π.boxes))
  have hinf_set : ({n : ℕ | Bn n = B'} : Set ℕ).Infinite :=
    (Set.infinite_coe_iff.mp hinf).mono fun n hn ↦ congr_arg Subtype.val hn
  have hB'_lower_i : B'.lower i < p i := by
    obtain ⟨n, hn⟩ := hinf_set.nonempty
    have : 0 < δ₀ / (n + 1 : ℝ) := by positivity
    have hlt := hBn_lt n; rw [hn] at hlt; linarith
  have hB'_upper_i : p i ≤ B'.upper i :=
    le_of_le_add_div_inf hδ₀ (hinf_set.mono fun n hn ↦ by
      have hle := hBn_le n; rw [hn] at hle
      change p i ≤ B'.upper i + δ₀ / (n + 1 : ℝ); linarith)
  have hB'_other : ∀ k ≠ i, B'.lower k ≤ p k ∧ p k < B'.upper k := by
    obtain ⟨n, hn⟩ := hinf_set.nonempty
    intro k hk; have := hBn_other n k hk; rwa [hn] at this
  have hB'_upper_eq : B'.upper i = p i := by
    refine le_antisymm ?_ hB'_upper_i
    by_contra hlt; push Not at hlt
    have hdisj : B ≠ B' := fun heq ↦ by
      rw [← heq, hB_lo] at hB'_lower_i; exact lt_irrefl _ hB'_lower_i
    have hIoo_ne : (Box.Ioo B ∩ Box.Ioo B').Nonempty := by
      refine box_Ioo_inter_nonempty fun k ↦ ?_
      simp only [lt_min_iff, max_lt_iff]
      have hB_up : p k < B.upper k := by rw [← hB_lo]; exact B.lower_lt_upper k
      rw [congr_fun hB_lo k]
      by_cases hk : k = i
      · subst hk; exact ⟨⟨hB_up, hB'_lower_i.trans hB_up⟩, ⟨hlt, hB'_lower_i.trans hlt⟩⟩
      · have := (hB'_other k hk).1; have := (hB'_other k hk).2
        exact ⟨⟨hB_up, by linarith⟩, ⟨by assumption, by linarith⟩⟩
    exact (Set.not_disjoint_iff_nonempty_inter.mpr hIoo_ne)
      (box_disjoint_coe_iff_disjoint_Ioo.mp (π.disjoint_coe_of_mem hB_mem hB'_mem hdisj))
  have hB'_lower_i' : B'.lower i' < p i' := by
    refine lt_of_le_of_ne (hB'_other i' hii'.symm).1 fun heq ↦ ?_
    let f₂' : BoxFace d := ⟨B', false, i'⟩
    have hf₂'_coord : f₂'.coord = f₂.coord := by
      have hp_ax : p i' = f₂.coord := by rw [hp₂, BoxFace.lowerVertex, Function.update_self]
      simp [f₂', BoxFace.coord, heq, hp_ax]
    have hf₂'_int : f₂' ∈ intFaces π :=
      mem_intFaces.mpr ⟨hB'_mem, by simpa [BoxFace.isInterior, f₂', hf₂'_coord] using
        (mem_intFaces.mp hf₂_int).2⟩
    have hp_in_f₂' : p ∈ f₂'.toSet := ⟨by simp [f₂', BoxFace.coord, heq], fun k hk ↦ by
      by_cases hki : k = i
      · subst hki; exact ⟨hB'_lower_i.le, hB'_upper_eq.symm.le⟩
      · exact ⟨(hB'_other k hki).1, (hB'_other k hki).2.le⟩⟩
    have hadj : intFaceAdj π f₂ f₂' := ⟨hf₂_int, hf₂'_int, rfl, ⟨p, hp_in_f₂, hp_in_f₂'⟩⟩
    have hf₂'_in_S₂ : f₂' ∈ S₂ := mem_faceClass_iff.mpr
      ⟨hf₂'_int, Relation.EqvGen.trans _ _ _ (mem_faceClass_iff.mp hf₂_mem).2
        (Relation.EqvGen.rel _ _ hadj)⟩
    have hB'_le_p : B'.lower ≤ p := fun k ↦ by
      by_cases hki : k = i
      · subst hki; exact hB'_lower_i.le
      · exact (hB'_other k hki).1
    have hB'_lt_p : B'.lower < f₂.lowerVertex := by
      rw [← hp₂]; exact Pi.lt_def.mpr ⟨hB'_le_p, i, hB'_lower_i⟩
    exact classMinFace_minimal hS₂_ne hf₂'_in_S₂
      ⟨rfl, fun k _ ↦ ⟨le_rfl, (B'.lower_lt_upper k).le⟩⟩ hB'_lt_p
  let f₁' : BoxFace d := ⟨B', true, i⟩
  have hf₁'_coord : f₁'.coord = f₁.coord := by
    have hp_ax : p i = f₁.coord := by rw [hp₁, BoxFace.lowerVertex, Function.update_self]
    simp [f₁', BoxFace.coord, hB'_upper_eq, hp_ax]
  have hf₁'_int : f₁' ∈ intFaces π :=
    mem_intFaces.mpr ⟨hB'_mem, by simpa [BoxFace.isInterior, f₁', hf₁'_coord] using
      (mem_intFaces.mp hf₁_int).2⟩
  have hp_in_f₁' : p ∈ f₁'.toSet :=
    ⟨by simp [f₁', BoxFace.coord, hB'_upper_eq],
      fun k hk ↦ ⟨(hB'_other k hk).1, (hB'_other k hk).2.le⟩⟩
  have hadj : intFaceAdj π f₁ f₁' := ⟨hf₁_int, hf₁'_int, rfl, ⟨p, hp_in_f₁, hp_in_f₁'⟩⟩
  have hf₁'_in_S₁ : f₁' ∈ S₁ := mem_faceClass_iff.mpr
    ⟨hf₁'_int, Relation.EqvGen.trans _ _ _ (mem_faceClass_iff.mp hf₁_mem).2
      (Relation.EqvGen.rel _ _ hadj)⟩
  have hv_le_p : f₁'.lowerVertex ≤ p := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp [f₁', BoxFace.lowerVertex, BoxFace.coord, hB'_upper_eq]
    · simp only [f₁', BoxFace.lowerVertex, Function.update_of_ne hk]; exact (hB'_other k hk).1
  have hv_lt_p : f₁'.lowerVertex < f₁.lowerVertex := by
    rw [← hp₁]
    exact Pi.lt_def.mpr ⟨hv_le_p, i', by
      simpa [f₁', BoxFace.lowerVertex, Function.update_of_ne hii'.symm] using hB'_lower_i'⟩
  exact classMinFace_minimal hS₁_ne hf₁'_in_S₁ f₁'.lowerVertex_mem hv_lt_p

/-! ### Main Theorems -/

/-- Part (i) of Lemma `l:JoseStrongEstimate`: for any partition `π` of a `d`-dimensional
hypercuboid `C` (`0 < d`), the intersection of `Box.Ioo C` with the union of the tile boundaries
is covered by at most `π.boxes.card - 1` axis-perpendicular hyperplanes, containing every
interior face coordinate `(i, B.lower i)` and `(i, B.upper i)` strictly inside
`(C.lower i, C.upper i)`. -/
theorem hypercuboid_tiling_interior_hyperplanes {d : ℕ} (hd : 0 < d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) :
    ∃ H : Finset (Fin d × ℝ),
      H.card ≤ π.boxes.card - 1 ∧
      (∀ p ∈ H, C.lower p.1 < p.2 ∧ p.2 < C.upper p.1) ∧
      (∀ B ∈ π.boxes, ∀ i : Fin d,
        (C.lower i < B.lower i → B.lower i < C.upper i → (i, B.lower i) ∈ H) ∧
        (C.lower i < B.upper i → B.upper i < C.upper i → (i, B.upper i) ∈ H)) ∧
      (Box.Ioo C ∩ ⋃ B ∈ π.boxes, frontier (Box.Icc B)) ⊆
        ⋃ p ∈ H, {x : Fin d → ℝ | x p.1 = p.2} := by
  classical
  let H : Finset (Fin d × ℝ) := (intFaces π).image (fun f ↦ (f.axis, f.coord))
  let T : Finset (Finset (BoxFace d)) := (intFaces π).image (faceClass π)
  let classPair : Finset (BoxFace d) → Fin d × ℝ := fun S ↦
    if hS : S.Nonempty then ((classMinFace S hS).axis, (classMinFace S hS).coord)
    else (⟨0, hd⟩, 0)
  have hH_sub : H ⊆ T.image classPair := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩
    refine Finset.mem_image.mpr ⟨faceClass π f, Finset.mem_image_of_mem _ hf, ?_⟩
    have hS : (faceClass π f).Nonempty := ⟨f, mem_faceClass_self hf⟩
    have hrel := (mem_faceClass_iff.mp (classMinFace_mem hS)).2
    simp only [classPair, dite_eq_left hS]
    exact Prod.ext (eqvGen_intFaceAdj_axis hrel).symm (eqvGen_intFaceAdj_coord hrel).symm
  have hH_le_T : H.card ≤ T.card := (Finset.card_le_card hH_sub).trans Finset.card_image_le
  have hC_lower_mem : C.lower ∈ π.boxes.image Box.lower := by
    have hcov : (⋃ B ∈ π.boxes, Box.Icc B) = Box.Icc C :=
      (prepartition_isPartition_iff_closed_tiling π).mp hπ
    have hmem : C.lower ∈ ⋃ B ∈ π.boxes, Box.Icc B := by rw [hcov]; exact C.lower_mem_Icc
    rcases Set.mem_iUnion₂.mp hmem with ⟨B₀, hB₀_mem, hB₀_Icc⟩
    exact Finset.mem_image.mpr ⟨B₀, hB₀_mem,
      le_antisymm hB₀_Icc.1 (Box.le_iff_bounds.mp (π.le_of_mem hB₀_mem)).1⟩
  have hT_maps : ∀ S ∈ T, classMinPt S ∈ (π.boxes.image Box.lower).erase C.lower := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨f₀, hf₀, rfl⟩
    obtain ⟨B, hB_mem, hB_lower⟩ := exists_box_lower_eq_classMinPt hd hπ hf₀
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_image.mpr ⟨B, hB_mem, hB_lower⟩⟩
    have hS_ne : (faceClass π f₀).Nonempty := ⟨f₀, mem_faceClass_self hf₀⟩
    have hmin_mem : classMinFace (faceClass π f₀) hS_ne ∈ intFaces π :=
      faceClass_subset f₀ (classMinFace_mem hS_ne)
    have hlt := (mem_intFaces.mp hmin_mem).2.1
    have hval := congr_fun heq (classMinFace (faceClass π f₀) hS_ne).axis
    rw [classMinPt, dite_eq_left hS_ne, BoxFace.lowerVertex, Function.update_self] at hval
    linarith
  have hinj : Set.InjOn classMinPt (T : Set (Finset (BoxFace d))) := by
    rintro S₁ hS₁ S₂ hS₂ hp
    rcases Finset.mem_image.mp hS₁ with ⟨f₁, hf₁, rfl⟩
    rcases Finset.mem_image.mp hS₂ with ⟨f₂, hf₂, rfl⟩
    exact classMinPt_inj hd hπ hf₁ hf₂ hp
  have hT_le : T.card ≤ π.boxes.card - 1 := by
    have h1 := Finset.card_le_card_of_injOn classMinPt hT_maps hinj
    rw [Finset.card_erase_of_mem hC_lower_mem] at h1
    exact h1.trans (Nat.sub_le_sub_right Finset.card_image_le 1)
  refine ⟨H, hH_le_T.trans hT_le, ?_, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨f, hf, rfl⟩; exact (mem_intFaces.mp hf).2
  · intro B hB i
    refine ⟨fun h1 h2 ↦ ?_, fun h1 h2 ↦ ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨B, false, i⟩,
        mem_intFaces.mpr ⟨hB, by simpa [BoxFace.isInterior, BoxFace.coord] using ⟨h1, h2⟩⟩,
        by simp [BoxFace.coord]⟩
    · exact Finset.mem_image.mpr ⟨⟨B, true, i⟩,
        mem_intFaces.mpr ⟨hB, by simpa [BoxFace.isInterior, BoxFace.coord] using ⟨h1, h2⟩⟩,
        by simp [BoxFace.coord]⟩
  · intro x ⟨hxC, hx_fr⟩
    rcases Set.mem_iUnion₂.mp hx_fr with ⟨B, hB_mem, hxB_fr⟩
    have hIoo_int : Box.Ioo B ⊆ interior (Box.Icc B) :=
      interior_maximal B.Ioo_subset_Icc (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo)
    have hx_diff : x ∈ Box.Icc B \ interior (Box.Icc B) := by
      have hfr : frontier (Box.Icc B) = Box.Icc B \ interior (Box.Icc B) := by
        rw [Box.Icc_def, isClosed_Icc.frontier_eq]
      rwa [← hfr]
    have hx_not_Ioo : x ∉ Box.Ioo B := fun h ↦ hx_diff.2 (hIoo_int h)
    have hex_i : ∃ i : Fin d, ¬ (B.lower i < x i ∧ x i < B.upper i) := by
      by_contra hall; push Not at hall; exact hx_not_Ioo fun i _ ↦ hall i
    rcases hex_i with ⟨i, hi⟩
    have hi_le : B.lower i ≤ x i ∧ x i ≤ B.upper i := ⟨hx_diff.1.1 i, hx_diff.1.2 i⟩
    have hiC : C.lower i < x i ∧ x i < C.upper i := hxC i trivial
    rcases hi_le.1.eq_or_lt with hlo | hlo
    · refine Set.mem_iUnion₂.mpr ⟨(i, B.lower i), ?_, hlo.symm⟩
      exact Finset.mem_image.mpr ⟨⟨B, false, i⟩,
        mem_intFaces.mpr ⟨hB_mem, by simp [BoxFace.isInterior, BoxFace.coord, hlo, hiC]⟩,
        by simp [BoxFace.coord]⟩
    · have hup : x i = B.upper i := by
        by_contra hne; exact hi ⟨hlo, lt_of_le_of_ne hi_le.2 hne⟩
      refine Set.mem_iUnion₂.mpr ⟨(i, B.upper i), ?_, hup⟩
      exact Finset.mem_image.mpr ⟨⟨B, true, i⟩,
        mem_intFaces.mpr ⟨hB_mem, by simp [BoxFace.isInterior, BoxFace.coord, ← hup, hiC]⟩,
        by simp [BoxFace.coord]⟩

private theorem boxCoords_card_le_two_add_filter {d : ℕ} {C : Box (Fin d)}
    {π : Prepartition C} {H : Finset (Fin d × ℝ)}
    (hH_cov : ∀ B ∈ π.boxes, ∀ i : Fin d,
      (C.lower i < B.lower i → B.lower i < C.upper i → (i, B.lower i) ∈ H) ∧
      (C.lower i < B.upper i → B.upper i < C.upper i → (i, B.upper i) ∈ H))
    (i : Fin d) :
    (boxCoords π i).card ≤ 2 + (H.filter (fun p ↦ p.1 = i)).card := by
  classical
  let Hi : Finset ℝ := (H.filter (fun p ↦ p.1 = i)).image Prod.snd
  have hsub : boxCoords π i ⊆ ({C.lower i, C.upper i} : Finset ℝ) ∪ Hi := by
    intro t ht
    rcases mem_boxCoords.mp ht with ⟨B, hB, rfl | rfl⟩
    · have hbounds := Box.le_iff_bounds.mp (π.le_of_mem hB)
      have hlo : C.lower i ≤ B.lower i := hbounds.1 i
      have hhi : B.lower i ≤ C.upper i := (B.lower_lt_upper i).le.trans (hbounds.2 i)
      rcases hlo.eq_or_lt with h1 | h1; · simp [h1]
      rcases hhi.eq_or_lt with h2 | h2; · simp [h2]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, B.lower i), Finset.mem_filter.mpr ⟨(hH_cov B hB i).1 h1 h2, rfl⟩, rfl⟩)
    · have hbounds := Box.le_iff_bounds.mp (π.le_of_mem hB)
      have hlo : C.lower i ≤ B.upper i := (hbounds.1 i).trans (B.lower_lt_upper i).le
      have hhi : B.upper i ≤ C.upper i := hbounds.2 i
      rcases hlo.eq_or_lt with h1 | h1; · simp [h1]
      rcases hhi.eq_or_lt with h2 | h2; · simp [h2]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, B.upper i), Finset.mem_filter.mpr ⟨(hH_cov B hB i).2 h1 h2, rfl⟩, rfl⟩)
  have h1 := Finset.card_le_card hsub
  have h2 : (({C.lower i, C.upper i} : Finset ℝ) ∪ Hi).card ≤
      ({C.lower i, C.upper i} : Finset ℝ).card + Hi.card := Finset.card_union_le _ _
  have h3 : ({C.lower i, C.upper i} : Finset ℝ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have h4 : Hi.card ≤ (H.filter (fun p ↦ p.1 = i)).card := Finset.card_image_le
  omega

/-- Part (ii) of Lemma `l:JoseStrongEstimate`: in dimension `d ≥ 2`, there exist distinct axes
`i ≠ j` such that `(boxCoords π i).card + (boxCoords π j).card ≤ 2 * (n - 1) / d + 4`. -/
theorem hypercuboid_tiling_coord_pair_bound {d : ℕ} (hd : 2 ≤ d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition) :
    ∃ i j : Fin d, i ≠ j ∧
      ((boxCoords π i).card + (boxCoords π j).card : ℝ) ≤
        2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 4 := by
  classical
  have hd_pos : 0 < d := by omega
  obtain ⟨H, hH_card, _, hH_cov, _⟩ := hypercuboid_tiling_interior_hyperplanes hd_pos hπ
  have hsum_nat : ∑ i : Fin d, (boxCoords π i).card ≤ 2 * d + (π.boxes.card - 1) := by
    calc ∑ i : Fin d, (boxCoords π i).card
        ≤ ∑ i : Fin d, (2 + (H.filter (fun p ↦ p.1 = i)).card) :=
          Finset.sum_le_sum fun i _ ↦ boxCoords_card_le_two_add_filter hH_cov i
      _ = 2 * d + ∑ i : Fin d, (H.filter (fun p ↦ p.1 = i)).card := by
          simp [Finset.sum_add_distrib, mul_comm]
      _ = 2 * d + H.card := by
          congr 1
          exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := H)
            (t := Finset.univ) fun p _ ↦ Finset.mem_univ p.1).symm
      _ ≤ 2 * d + (π.boxes.card - 1) := Nat.add_le_add_left hH_card (2 * d)
  have hne_boxes : 1 ≤ π.boxes.card := hπ.nonempty_boxes.card_pos
  have hsum_real : ∑ i : Fin d, ((boxCoords π i).card : ℝ) ≤
      2 * (d : ℝ) + ((π.boxes.card : ℝ) - 1) := by
    have hcast : ((∑ i : Fin d, (boxCoords π i).card : ℕ) : ℝ) ≤
        ((2 * d + (π.boxes.card - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    push_cast at hcast
    rwa [Nat.cast_sub hne_boxes, Nat.cast_one] at hcast
  let a : Fin d → ℝ := fun i ↦ ((boxCoords π i).card : ℝ)
  have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ a huniv
  have her_ne : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega)
  obtain ⟨j, hj_mem, hj⟩ := Finset.exists_min_image (Finset.univ.erase i) a her_ne
  have hij : i ≠ j := (Finset.mem_erase.mp hj_mem).1.symm
  have haij : a i ≤ a j := hi j (Finset.mem_univ j)
  have hcard_er : ((Finset.univ.erase i).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  have hsum_er : ((d : ℝ) - 1) * a j ≤ ∑ k ∈ Finset.univ.erase i, a k := by
    calc ((d : ℝ) - 1) * a j
        = ∑ _k ∈ Finset.univ.erase i, a j := by rw [Finset.sum_const, nsmul_eq_mul, hcard_er]
      _ ≤ ∑ k ∈ Finset.univ.erase i, a k := Finset.sum_le_sum fun k hk ↦ hj k hk
  have hsplit : ∑ k : Fin d, a k = a i + ∑ k ∈ Finset.univ.erase i, a k :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ i)).symm
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hprod : (d : ℝ) * (a i + a j) ≤ 2 * ∑ k : Fin d, a k := by nlinarith
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by positivity
  refine ⟨i, j, hij, ?_⟩
  have h1 : (d : ℝ) * (a i + a j) ≤ 2 * (2 * (d : ℝ) + ((π.boxes.card : ℝ) - 1)) := by
    linarith [hprod, hsum_real]
  change a i + a j ≤ 2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 4
  calc a i + a j = ((d : ℝ) * (a i + a j)) / (d : ℝ) := by field_simp [hd_pos_r.ne']
    _ ≤ (2 * (2 * (d : ℝ) + ((π.boxes.card : ℝ) - 1))) / (d : ℝ) :=
        div_le_div_of_nonneg_right h1 hd_pos_r.le
    _ = 2 * ((π.boxes.card : ℝ) - 1) / (d : ℝ) + 4 := by field_simp [hd_pos_r.ne']; ring

/-- For any two distinct axes `i ≠ j` in a `d`-dimensional hypercuboid tiling (`d ≥ 2`), the
combined count of `i`-th and `j`-th tile coordinates is at most `n + 3` (`Remark`, `main.tex:1267`).
-/
theorem hypercuboid_tiling_coord_pair_le_n_add_three {d : ℕ} (hd : 2 ≤ d)
    {C : Box (Fin d)} {π : Prepartition C} (hπ : π.IsPartition) (i j : Fin d)
    (hij : i ≠ j) :
    (boxCoords π i).card + (boxCoords π j).card ≤ π.boxes.card + 3 := by
  classical
  have hd_pos : 0 < d := Nat.lt_of_lt_of_le (by decide) hd
  obtain ⟨H, hH_card, _, hH_cov, _⟩ := hypercuboid_tiling_interior_hyperplanes hd_pos hπ
  have hi := boxCoords_card_le_two_add_filter hH_cov i
  have hj := boxCoords_card_le_two_add_filter hH_cov j
  have hdisj : Disjoint (H.filter (fun p ↦ p.1 = i)) (H.filter (fun p ↦ p.1 = j)) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    exact hij ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)
  have hsum_le : (H.filter (fun p ↦ p.1 = i)).card + (H.filter (fun p ↦ p.1 = j)).card ≤
      H.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hne : 1 ≤ π.boxes.card := hπ.nonempty_boxes.card_pos
  omega

/-- Lemma `l:coordvaluesforrectangles`: in any rectangle tiling with `n` rectangles, the number of
`x`-coordinates plus the number of `y`-coordinates of the tile vertices is at most `n + 3`. -/
theorem rectangle_tiling_coord_sum_le {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) :
    (boxCoords π 0).card + (boxCoords π 1).card ≤ π.boxes.card + 3 :=
  hypercuboid_tiling_coord_pair_le_n_add_three le_rfl hπ 0 1 (by decide)

/-- Side-length ratio bound for hypercube tilings (`main.tex:1261-1263`): if a `d`-dimensional
hypercuboid `C` is tiled by `n` hypercubes, then every side length of `C` is at most `n` times
every other side length of `C`. -/
theorem hypercuboid_longest_le_card_mul_shortest {d : ℕ} (hd : 0 < d) {C : Box (Fin d)}
    {π : Prepartition C} (hπ : π.IsPartition)
    (hcube : ∀ B ∈ π.boxes, IsHypercube B) :
    ∀ i j : Fin d,
      C.upper i - C.lower i ≤ (π.boxes.card : ℝ) * (C.upper j - C.lower j) := by
  let k₀ : Fin d := ⟨0, hd⟩
  open MeasureTheory in
  have hvol_eq : (∏ k : Fin d, (C.upper k - C.lower k)) =
      ∑ B ∈ π.boxes, (B.upper k₀ - B.lower k₀) ^ d := by
    have hm := π.measure_iUnion_toReal (volume : Measure (Fin d → ℝ))
    rw [hπ.iUnion_eq] at hm
    have hm' : (∏ k : Fin d, (C.upper k - C.lower k)) =
        ∑ B ∈ π.boxes, ∏ k : Fin d, (B.upper k - B.lower k) := by
      simpa [measureReal_def, Box.volume_apply'] using hm
    rw [hm']
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.prod_congr rfl fun k _ ↦ (isHypercube_def B).mp (hcube B hB) k k₀]
    simp
  intro i j
  have hB_le : ∀ B ∈ π.boxes,
      (B.upper k₀ - B.lower k₀) ^ d ≤
        (C.upper j - C.lower j) * ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) := by
    intro B hB
    have hbounds := Box.le_iff_bounds.mp (π.le_of_mem hB)
    have hside_j : B.upper k₀ - B.lower k₀ ≤ C.upper j - C.lower j := by
      rw [(isHypercube_def B).mp (hcube B hB) k₀ j]
      exact sub_le_sub (hbounds.2 j) (hbounds.1 j)
    have hcard_er : d = 1 + (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hpow_eq : (B.upper k₀ - B.lower k₀) ^ d =
        (B.upper k₀ - B.lower k₀) *
          ∏ _k ∈ Finset.univ.erase i, (B.upper k₀ - B.lower k₀) := by
      calc (B.upper k₀ - B.lower k₀) ^ d
          = (B.upper k₀ - B.lower k₀) ^ (1 + (Finset.univ.erase i).card) :=
            congrArg _ hcard_er
        _ = (B.upper k₀ - B.lower k₀) *
            ∏ _k ∈ Finset.univ.erase i, (B.upper k₀ - B.lower k₀) := by
            rw [pow_add, pow_one, Finset.prod_const]
    have hprod_er_le : (∏ _k ∈ Finset.univ.erase i, (B.upper k₀ - B.lower k₀)) ≤
        ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr (B.lower_lt_upper k₀).le)
        fun k _ ↦ ?_
      rw [(isHypercube_def B).mp (hcube B hB) k₀ k]
      exact sub_le_sub (hbounds.2 k) (hbounds.1 k)
    rw [hpow_eq]
    exact mul_le_mul hside_j hprod_er_le
      (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (B.lower_lt_upper k₀).le)
      (sub_nonneg.mpr (C.lower_lt_upper j).le)
  have hC_prod : (C.upper i - C.lower i) * ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) ≤
      (π.boxes.card : ℝ) * (C.upper j - C.lower j) *
        ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) := by
    have hC_eq : (C.upper i - C.lower i) * ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) =
        ∏ k : Fin d, (C.upper k - C.lower k) :=
      Finset.mul_prod_erase Finset.univ (fun k ↦ C.upper k - C.lower k) (Finset.mem_univ i)
    calc (C.upper i - C.lower i) * ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k)
        = ∑ B ∈ π.boxes, (B.upper k₀ - B.lower k₀) ^ d := hC_eq.trans hvol_eq
      _ ≤ ∑ _B ∈ π.boxes,
          (C.upper j - C.lower j) * ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) :=
          Finset.sum_le_sum hB_le
      _ = (π.boxes.card : ℝ) * (C.upper j - C.lower j) *
          ∏ k ∈ Finset.univ.erase i, (C.upper k - C.lower k) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  exact le_of_mul_le_mul_right hC_prod
    (Finset.prod_pos fun k _ ↦ sub_pos.mpr (C.lower_lt_upper k))

end

end Papers.arxiv_2201_11545
