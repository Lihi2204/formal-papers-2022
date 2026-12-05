module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Abolfazl Aghili, Hanieh Mirebrahimi,
   Ameneh Babaee, "On the Targeted Complexity of a Map", arXiv:2209.06494 (v1),
   https://arxiv.org/abs/2209.06494. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_06494.TargetedScottAndHigher

import PaperLib.Topology.Homotopy.CupLengthComplexity

/-!
# Formal Counterexamples for Source Formalization Notes

This module constructs explicit compiling counterexamples on canonical topological spaces (`Circle`,
`Sphere2`, `ℂ`, `ℝ`, `PUnit`, and the 4-point finite topological circle `K(S¹)`) documenting the
boundary hypotheses required for the statements in Aghili, Mirebrahimi, and Babaee
(`arXiv:2209.06494v1`) whose unguarded forms fail (see `Papers/arxiv_2209_06494/README.md`,
`## Formalization Notes`):

1. **Proposition 3.2 and Proposition 3.3**: homotopic Hurewicz
   fibrations `fst, snd : ℂ × ℂ → ℂ` satisfy `fst '' B = snd '' B = Circle` on
   `B = {(u, exp(π Re(u))) | u ∈ Circle}`, yet `TC^P(fst, B) = 0 ≠ TC^P(snd, B)` without
   fiber saturation (`exists_homotopic_fibrations_pavesicTargetedTC_ne`), while `g : ℝ³ → ℝ²`
   injective on `f(B)` (`Set.InjOn g (f '' B)`) can still have `TC^P(g ∘ f, B) = 0 < TC^P(f, B)`
   (`exists_injOn_pavesicTargetedTC_gt_comp_left`).
2. **Proposition 3.4 (Proposition 4, `arxiv.tex:327–329`)**: codomain normality (`NormalSpace Y`
   and `NormalSpace W`) does not imply `TC^P(f × g, B × D) ≤ TC^P(f, B) + TC^P(g, D)` even when
   `f, g` are Hurewicz fibrations between path-connected spaces; taking `X = Z = K(S¹)` (the
   4-point finite topological circle), `Y = W = PUnit`, `f = g = const`, and `B = D = {a₀}`
   gives `1 + 1 < 3 ≤ TC^P(f × g, B × D)`
   (`exists_codomainNormal_pavesicTargetedTC_prodMap_gt`).
3. **Proposition 4.1 and Section 4 codomain bound (line 443)**: for the Hurewicz
   fibration `constCirclePUnit : Circle → PUnit` and `B = {1}`,
   `TC^P(f, B) = 1 > 0 = TC^P(f) = TC(PUnit, f(B))`
   (`exists_fibration_pavesicTargetedTC_gt_pavesicFibrationTC`,
   `exists_fibration_pavesicTargetedTC_gt_shortRelativeTC`).
4. **Section 4 Examples (lines 390, 392, 400)**: `B = ∅` gives `TC^P(id_{Circle}, ∅) = 0 ≠ ⊤`,
   while `B = {1}` on `const Circle 0` gives `TC^P(const, {1}) = 1 ≠ 0 = cat(const)`
   (`exists_empty_target_pavesicTargetedTC_ne_top`,
   `exists_singleton_pavesicTargetedTC_ne_lsCategoryMap`,
   `exists_const_map_pavesicTargetedTC_ne_zero`).
5. **Proposition 4.5, Corollary 4.6, and Corollary 4.7
   (line 479)**: for `id_{S^2}` and nonempty `B = {northPole}`,
   `TC^P(id_{S^2}, {northPole}) = 1 < 2 ≤ TC(S^2) ≤ TC^S(id_{S^2})`
   (`exists_pavesicTargetedTC_lt_scottMapTC`); `B = ∅` on the Hurewicz fibration `id_{Circle}`
   gives `TC^P(id_{Circle}, ∅) = 0` despite `id_{Circle}` not being nullhomotopic
   (`exists_pavesicTargetedTC_eq_zero_not_nullhomotopic`, the sole failure case `B = ∅` of
   Corollary 4.6 forward); and `B = {1}` on the nullhomotopic Hurewicz fibration
   `constCirclePUnit : Circle → PUnit` (which also admits a global section) gives
   `TC^P(constCirclePUnit, {1}) = 1 ≠ 0 = TC(PUnit)`
   (`exists_nullhomotopic_pavesicTargetedTC_ne_zero`,
   `exists_homotopy_section_fibration_pavesicTargetedTC_ne_codomainTC`).
6. **Section 6 Remarks (lines 639, 640, 652)**: for `B = {1, -1} ⊆ Circle`, `TC_2(id, B) = ⊤ ≠ 1 =
   TC^S(id, B)`; for `B = ∅`, `TC_2(id, ∅) = 0 ≠ 1 = TC_2(id)`; and homotopic maps `const Circle 0`
   and `subtypeVal : Circle → ℂ` have `TC_2(const, univ) = 0 ≠ TC_2(subtypeVal, univ)`
   (`exists_higherTargetedMapTC_two_ne_scottTargetedTC`,
   `exists_empty_target_higherTargetedMapTC_ne_higherMapTC`,
   `exists_homotopic_maps_higherTargetedMapTC_ne`).

## Main declarations

- `Papers.arxiv_2209_06494.constCirclePUnit`: canonical constant Hurewicz fibration
  `Circle → PUnit`.
- `Papers.arxiv_2209_06494.exists_homotopic_fibrations_pavesicTargetedTC_ne`,
  `Papers.arxiv_2209_06494.exists_injOn_pavesicTargetedTC_gt_comp_left`,
  `Papers.arxiv_2209_06494.exists_codomainNormal_pavesicTargetedTC_prodMap_gt`: counterexamples
  to unguarded Propositions 3.2, 3.3, and 3.4
  (`arxiv.tex:327–329`).
- `Papers.arxiv_2209_06494.exists_fibration_pavesicTargetedTC_gt_pavesicFibrationTC`,
  `Papers.arxiv_2209_06494.exists_fibration_pavesicTargetedTC_gt_shortRelativeTC`: counterexamples
  to unguarded Proposition 4.1 and line 443.
- `Papers.arxiv_2209_06494.exists_empty_target_pavesicTargetedTC_ne_top`,
  `Papers.arxiv_2209_06494.exists_singleton_pavesicTargetedTC_ne_lsCategoryMap`,
  `Papers.arxiv_2209_06494.exists_const_map_pavesicTargetedTC_ne_zero`,
  `Papers.arxiv_2209_06494.exists_pavesicTargetedTC_lt_scottMapTC`,
  `Papers.arxiv_2209_06494.exists_pavesicTargetedTC_eq_zero_not_nullhomotopic`,
  `Papers.arxiv_2209_06494.exists_nullhomotopic_pavesicTargetedTC_ne_zero`,
  `Papers.arxiv_2209_06494.exists_homotopy_section_fibration_pavesicTargetedTC_ne_codomainTC`:
  counterexamples to Section 4 Examples, , , and Corollary 4.7.
- `Papers.arxiv_2209_06494.exists_higherTargetedMapTC_two_ne_scottTargetedTC`,
  `Papers.arxiv_2209_06494.exists_empty_target_higherTargetedMapTC_ne_higherMapTC`,
  `Papers.arxiv_2209_06494.exists_homotopic_maps_higherTargetedMapTC_ne`: counterexamples to
  Section 6 remarks (lines 639, 640, 652).
-/

public section

open Set Complex ContinuousMap TopologicalSpace Topology
open scoped unitInterval

namespace Papers.arxiv_2209_06494

noncomputable section SourceErrataCounterexamples

private theorem normalizedLSCategory_circle_eq_one :
    TauCeti.normalizedLSCategory Circle = 1 :=
  (TauCeti.topologicalComplexity_eq_normalizedLSCategory_of_isTopologicalGroup Circle).symm.trans
    TauCeti.topologicalComplexity_circle

private lemma not_nullhomotopic_id_circle :
    ¬ (ContinuousMap.id Circle).Nullhomotopic := by
  rintro ⟨c, hnull⟩
  have hcat0 : TauCeti.normalizedLSCategory Circle = 0 := by
    rw [TauCeti.normalizedLSCategory_eq_zero_iff]
    exact (contractible_iff_id_nullhomotopic Circle).mpr ⟨c, hnull⟩
  rw [normalizedLSCategory_circle_eq_one] at hcat0
  exact one_ne_zero hcat0

private lemma nullhomotopic_circle_exp_comp (φ : C(Circle, ℝ)) :
    (Circle.exp.comp φ).Nullhomotopic := by
  obtain ⟨r₀, ⟨Hr⟩⟩ := id_nullhomotopic ℝ
  refine ⟨Circle.exp r₀, ⟨{
    toFun := fun p ↦ Circle.exp (Hr (p.1, φ p.2))
    continuous_toFun := Circle.exp.continuous.comp (Hr.continuous.comp
      (continuous_fst.prodMk (φ.continuous.comp continuous_snd)))
    map_zero_left := fun z ↦ by
      have hz := Hr.apply_zero (φ z)
      change Circle.exp (Hr (0, φ z)) = Circle.exp (φ z)
      rw [hz]
      rfl
    map_one_left := fun z ↦ by
      have hz := Hr.apply_one (φ z)
      change Circle.exp (Hr (1, φ z)) = Circle.exp r₀
      rw [hz]
      rfl }⟩⟩

/-- Constant fibration `Circle → PUnit`. -/
@[expose] def constCirclePUnit : C(Circle, PUnit) :=
  ContinuousMap.const Circle PUnit.unit

/-- `constCirclePUnit` is a Hurewicz fibration. -/
theorem isHurewiczFibration_constCirclePUnit.{w} :
    TauCeti.IsHurewiczFibration.{w} constCirclePUnit :=
  TauCeti.isHurewiczFibration_of_subsingleton

/-- `pavesicFibrationTC constCirclePUnit = 0`. -/
theorem pavesicFibrationTC_constCirclePUnit :
    pavesicFibrationTC constCirclePUnit = 0 := by
  rw [pavesicFibrationTC_def, TauCeti.sectionalCategory_eq_zero_iff]
  refine ⟨⟨fun q ↦ Path.refl q.1, ?_⟩, ⟨{
    toFun := fun p ↦ p.2
    continuous_toFun := continuous_snd
    map_zero_left := fun q ↦ Prod.ext rfl (Subsingleton.elim _ _)
    map_one_left := fun _ ↦ rfl }⟩⟩
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_fst.comp continuous_fst

/-- **Counterexample to Proposition 4.1**: for the Hurewicz fibration
`constCirclePUnit : Circle → PUnit` and `B = {1}`, `TC^P(f, B) = 1 > 0 = TC^P(f)`. -/
theorem exists_fibration_pavesicTargetedTC_gt_pavesicFibrationTC.{w} :
    ∃ (f : C(Circle, PUnit)) (B : Set Circle),
      TauCeti.IsHurewiczFibration.{w} f ∧
      pavesicFibrationTC f < pavesicTargetedTC f B := by
  refine ⟨constCirclePUnit, {(1 : Circle)}, isHurewiczFibration_constCirclePUnit, ?_⟩
  rw [pavesicFibrationTC_constCirclePUnit,
    pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one]
  exact zero_lt_one

/-- **Counterexample to Section 4 codomain bound (line 443)**: for the Hurewicz fibration
`constCirclePUnit : Circle → PUnit` and `B = {1}`, `TC^P(f, B) = 1 > 0 = TC(PUnit, f(B))`. -/
theorem exists_fibration_pavesicTargetedTC_gt_shortRelativeTC.{w} :
    ∃ (f : C(Circle, PUnit)) (B : Set Circle),
      TauCeti.IsHurewiczFibration.{w} f ∧
      shortRelativeTC PUnit (f '' B) < pavesicTargetedTC f B := by
  refine ⟨constCirclePUnit, {(1 : Circle)}, isHurewiczFibration_constCirclePUnit, ?_⟩
  have himg : constCirclePUnit '' ({(1 : Circle)} : Set Circle) = {PUnit.unit} :=
    Set.image_singleton
  rw [himg, shortRelativeTC_def,
    TauCeti.relativeTopologicalComplexity_singleton_eq_normalizedLSCategory,
    TauCeti.normalizedLSCategory_of_contractibleSpace,
    pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one]
  exact zero_lt_one

/-- **Counterexample to Section 4 Example (item 1, line 390)**: `TC^P(id_{Circle}, ∅) = 0 ≠ ⊤`. -/
theorem exists_empty_target_pavesicTargetedTC_ne_top :
    ∃ f : C(Circle, Circle),
      pavesicTargetedTC f ∅ = 0 ∧ pavesicTargetedTC f ∅ ≠ ⊤ :=
  ⟨ContinuousMap.id Circle, pavesicTargetedTC_empty _, by simp⟩

/-- **Counterexample to Section 4 Example (item 2, line 392)**: for `f = const Circle (0 : ℝ)`
and `b₀ = 1`, `TC^P(f, {b₀}) = cat(Circle) = 1 ≠ 0 = cat(f)`. -/
theorem exists_singleton_pavesicTargetedTC_ne_lsCategoryMap :
    ∃ (f : C(Circle, ℝ)) (b₀ : Circle),
      pavesicTargetedTC f {b₀} ≠ lsCategoryMap f := by
  refine ⟨ContinuousMap.const Circle (0 : ℝ), 1, ?_⟩
  rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one,
    lsCategoryMap_const]
  exact one_ne_zero

/-- **Counterexample to Section 4 Example (item 3, line 400)**: for `f = const Circle (0 : ℝ)`
and `B = {1} ≠ ∅`, `TC^P(f, B) = cat(Circle) = 1 ≠ 0`. -/
theorem exists_const_map_pavesicTargetedTC_ne_zero :
    ∃ (y₀ : ℝ) (B : Set Circle),
      B.Nonempty ∧ pavesicTargetedTC (ContinuousMap.const Circle y₀) B ≠ 0 := by
  refine ⟨0, {(1 : Circle)}, singleton_nonempty _, ?_⟩
  rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one]
  exact one_ne_zero

private lemma scottMapTC_circle_id_eq_one :
    scottMapTC (ContinuousMap.id Circle) = 1 := by
  have hle : scottMapTC (ContinuousMap.id Circle) ≤ 1 :=
    (scottMapTC_le_mixedMapTC _).trans
      ((mixedMapTC_le_pavesicFibrationTC (ContinuousMap.id Circle)).trans
        ((pavesicFibrationTC_id_eq Circle).trans TauCeti.topologicalComplexity_circle).le)
  have hge : 1 ≤ scottMapTC (ContinuousMap.id Circle) := by
    calc (1 : ℕ∞) = TauCeti.topologicalComplexity Circle :=
          TauCeti.topologicalComplexity_circle.symm
      _ = shortRelativeTC Circle univ := by
          rw [shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_univ_eq]
      _ = pavesicTargetedTC (ContinuousMap.id Circle) univ :=
          (pavesicTargetedTC_id_eq Circle univ).symm
      _ = pavesicFibrationTC (ContinuousMap.id Circle) :=
          pavesicTargetedTC_univ_eq (ContinuousMap.id Circle) Function.surjective_id
      _ = scottTargetedTC (ContinuousMap.id Circle) univ := by
          rw [pavesicFibrationTC_id_eq Circle, ← TauCeti.relativeTopologicalComplexity_univ_eq,
            ← shortRelativeTC_def, ← scottTargetedTC_id_eq]
      _ ≤ scottMapTC (ContinuousMap.id Circle) := by
          rw [← scottTargetedTC_univ_eq (ContinuousMap.id Circle)]
  exact le_antisymm hle hge

/-- **Counterexample to Proposition 4.5**: for `f = id_{S^2}` and the nonempty
singleton target `B = {northPole}`, `TC^P(id_{S^2}, {northPole}) = cat(S^2) = 1 < 2 ≤ TC(S^2) ≤
TC^S(id_{S^2})`. -/
theorem exists_pavesicTargetedTC_lt_scottMapTC :
    ∃ (f : C(Sphere2, Sphere2)) (B : Set Sphere2),
      B.Nonempty ∧ pavesicTargetedTC f B < scottMapTC f := by
  let northPole : Sphere2 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpath : PathConnectedSpace Sphere2 :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere hrank 0 zero_le_one)
  have hP : pavesicTargetedTC (ContinuousMap.id Sphere2) {northPole} = 1 := by
    rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_sphere2]
  have htc_le_sc : TauCeti.topologicalComplexity Sphere2 ≤
      scottMapTC (ContinuousMap.id Sphere2) := by
    rw [scottMapTC_eq_homotopicDistance₂, TauCeti.topologicalComplexity_def,
      TauCeti.sectionalCategory_def, homotopicDistance₂_def, homotopicDistance_def]
    refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
    refine TauCeti.SectionalCover.sectionalCategoryCount_le
      { opens := c.opens
        subset_iUnion := fun q _ ↦ c.subset_iUnion (mem_univ q)
        hasHomotopySection := fun i ↦ ?_ }
    obtain ⟨H⟩ := c.pairwise_homotopic i false true
    let s : C(c.opens i, C(I, Sphere2)) :=
      (H.toContinuousMap.comp
        ⟨fun p : c.opens i × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩).curry
    refine ⟨s, ⟨{
      toFun := fun p ↦ p.2.1
      continuous_toFun := continuous_subtype_val.comp continuous_snd
      map_zero_left := fun u ↦ Prod.ext (H.apply_zero u).symm (H.apply_one u).symm
      map_one_left := fun _ ↦ rfl }⟩⟩
  have : Nonempty Sphere2 := ⟨northPole⟩
  have hcount : (3 : ℕ∞) ≤ TauCeti.topologicalComplexityCount Sphere2 :=
    TopologicalComplexity.three_le_topologicalComplexityCount_even_sphere (k := 1) (le_refl 1)
  have h2_le_tc : (2 : ℕ∞) ≤ TauCeti.topologicalComplexity Sphere2 := by
    rw [TauCeti.topologicalComplexityCount_eq_topologicalComplexity_add_one] at hcount
    exact (WithTop.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hcount
  refine ⟨ContinuousMap.id Sphere2, {northPole}, singleton_nonempty _, ?_⟩
  rw [hP]
  exact lt_of_lt_of_le (by norm_num : (1 : ℕ∞) < 2) (h2_le_tc.trans htc_le_sc)

/-- **Counterexample to Corollary 4.6 (, forward direction)**:
`id_{Circle}` is a Hurewicz fibration with `TC^P(id_{Circle}, ∅) = 0`, yet `id_{Circle}` is
not nullhomotopic. (Only `B = ∅` fails the forward direction; for every nonempty `B`,
`nullhomotopic_of_pavesicTargetedTC_eq_zero` proves that `TC^P(f, B) = 0` implies `f` is
nullhomotopic.) -/
theorem exists_pavesicTargetedTC_eq_zero_not_nullhomotopic.{w} :
    ∃ f : C(Circle, Circle),
      TauCeti.IsHurewiczFibration.{w} f ∧
      pavesicTargetedTC f ∅ = 0 ∧
      ¬ f.Nullhomotopic :=
  ⟨ContinuousMap.id Circle, (Homeomorph.refl Circle).isHurewiczFibration.{w},
    pavesicTargetedTC_empty _, not_nullhomotopic_id_circle⟩

/-- **Counterexample to Corollary 4.6 (, reverse direction) and Corollary 4.7
(Corollary 2, line 479)**: `constCirclePUnit : C(Circle, PUnit)` is a nullhomotopic Hurewicz
fibration (which also admits a strict global section `ContinuousMap.const PUnit (1 : Circle)`),
yet for the proper target `B = {1}`, `TC^P(constCirclePUnit, {1}) = 1 ≠ 0 = TC(PUnit)`. -/
theorem exists_nullhomotopic_pavesicTargetedTC_ne_zero.{w} :
    ∃ (f : C(Circle, PUnit)) (B : Set Circle),
      TauCeti.IsHurewiczFibration.{w} f ∧
      f.Nullhomotopic ∧
      pavesicTargetedTC f B ≠ 0 := by
  refine ⟨constCirclePUnit, {(1 : Circle)}, isHurewiczFibration_constCirclePUnit,
    ⟨PUnit.unit, Homotopic.refl _⟩, ?_⟩
  rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one]
  exact one_ne_zero

/-- **Counterexample to Corollary 4.7 (Corollary 2, line 479)**: `constCirclePUnit : Circle → PUnit`
is a Hurewicz fibration admitting a global homotopy section on `univ` (in fact the strict section
`ContinuousMap.const PUnit (1 : Circle)`), yet for the proper target `B = {1}`,
`TC^P(constCirclePUnit, {1}) = 1 ≠ 0 = TC(PUnit)`. -/
theorem exists_homotopy_section_fibration_pavesicTargetedTC_ne_codomainTC.{w} :
    ∃ (f : C(Circle, PUnit)) (B : Set Circle),
      TauCeti.IsHurewiczFibration.{w} f ∧
      f.HasHomotopySectionOn univ ∧
      pavesicTargetedTC f B ≠ TauCeti.topologicalComplexity PUnit := by
  refine ⟨constCirclePUnit, {(1 : Circle)}, isHurewiczFibration_constCirclePUnit, ?_, ?_⟩
  · exact ContinuousMap.HasHomotopySectionOn.of_comp_eq
      (ContinuousMap.const (univ : Set PUnit) (1 : Circle))
      (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _)
  · rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory, normalizedLSCategory_circle_eq_one,
      (TauCeti.topologicalComplexity_eq_zero_iff (X := PUnit)).mpr inferInstance]
    exact one_ne_zero

/-- **Counterexample to Proposition 3.2**: `fst, snd : C(ℂ × ℂ, ℂ)` are
homotopic Hurewicz fibrations with `fst '' B = snd '' B = Circle` on the graph
`B = {(u, exp(π Re(u))) | u ∈ Circle}`, yet `TC^P(fst, B) = 0 ≠ TC^P(snd, B)`. -/
theorem exists_homotopic_fibrations_pavesicTargetedTC_ne.{w} :
    ∃ (f g : C(ℂ × ℂ, ℂ)) (B : Set (ℂ × ℂ)),
      TauCeti.IsHurewiczFibration.{w} f ∧
      TauCeti.IsHurewiczFibration.{w} g ∧
      f.Homotopic g ∧
      f '' B = g '' B ∧
      pavesicTargetedTC f B ≠ pavesicTargetedTC g B := by
  let α : C(Circle, Circle) :=
    ⟨fun u ↦ Circle.exp (Real.pi * (u : ℂ).re),
      Circle.exp.continuous.comp (continuous_const.mul (continuous_re.comp continuous_subtype_val))⟩
  let f : C(ℂ × ℂ, ℂ) := ContinuousMap.fst
  let g : C(ℂ × ℂ, ℂ) := ContinuousMap.snd
  let B : Set (ℂ × ℂ) := {p : ℂ × ℂ | ∃ u : Circle, p = ((u : ℂ), (α u : ℂ))}
  have hf : TauCeti.IsHurewiczFibration.{w} f := TauCeti.isHurewiczFibration_fst.{w} (B := ℂ) ℂ
  have hg : TauCeti.IsHurewiczFibration.{w} g :=
    (TauCeti.isHurewiczFibration_fst.{w} (B := ℂ) ℂ).comp_homeomorph (Homeomorph.prodComm ℂ ℂ)
  have hfg : f.Homotopic g :=
    ⟨{ toFun := fun q ↦ (1 - (q.1 : ℝ)) • q.2.1 + (q.1 : ℝ) • q.2.2
       continuous_toFun :=
         ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
           (continuous_fst.comp continuous_snd)).add
           ((continuous_subtype_val.comp continuous_fst).smul
             (continuous_snd.comp continuous_snd))
       map_zero_left := fun p ↦ by simp [f]
       map_one_left := fun p ↦ by simp [g] }⟩
  have hα_surj : ∀ y : Circle, ∃ u : Circle, α u = y := fun y ↦ by
    let θ : ℝ := (y : ℂ).arg
    have hθ : θ ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc (y : ℂ)
    have hpi : 0 < Real.pi := Real.pi_pos
    have habs : |θ / Real.pi| ≤ 1 :=
      abs_le.mpr ⟨by rw [le_div_iff₀ hpi]; linarith [hθ.1],
        by rw [div_le_iff₀ hpi]; linarith [hθ.2]⟩
    have hsq_le : (θ / Real.pi) ^ 2 ≤ 1 := by nlinarith [abs_le.mp habs]
    let u₀ : ℂ := ↑(θ / Real.pi) + ↑(Real.sqrt (1 - (θ / Real.pi) ^ 2)) * Complex.I
    have hu₀_norm : ‖u₀‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hre : u₀.re = θ / Real.pi := by simp [u₀]
      have him : u₀.im = Real.sqrt (1 - (θ / Real.pi) ^ 2) := by simp [u₀]
      rw [hre, him, Real.sq_sqrt (sub_nonneg.mpr hsq_le)]
      norm_num
    have hu₀_mem : u₀ ∈ Submonoid.unitSphere ℂ := by
      rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm]
      exact hu₀_norm
    refine ⟨⟨u₀, hu₀_mem⟩, ?_⟩
    have hre : Real.pi * ((⟨u₀, hu₀_mem⟩ : Circle) : ℂ).re = θ := by
      have hu₀_re : u₀.re = θ / Real.pi := by simp [u₀]
      change Real.pi * u₀.re = θ
      rw [hu₀_re]
      field_simp [hpi.ne']
    dsimp [α]
    rw [hre]
    exact Circle.exp_arg y
  have himg : f '' B = g '' B := by
    ext w
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨v, hv⟩ := hα_surj u
      exact ⟨((v : ℂ), (α v : ℂ)), ⟨v, rfl⟩, congrArg Subtype.val hv⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨((α u : ℂ), (α (α u) : ℂ)), ⟨α u, rfl⟩, rfl⟩
  have hf0 : pavesicTargetedTC f B = 0 := by
    have hy_mem : ∀ y : (f '' B : Set ℂ), y.1 ∈ Submonoid.unitSphere ℂ := fun y ↦ by
      obtain ⟨_, ⟨u, rfl⟩, hy⟩ := y.2
      change (u : ℂ) = y.1 at hy
      rw [← hy]
      exact u.2
    let toCircle : C((f '' B : Set ℂ), Circle) :=
      ⟨fun y ↦ ⟨y.1, hy_mem y⟩, continuous_subtype_val.subtype_mk hy_mem⟩
    let γRaw : C(((ℂ × ℂ) × (f '' B)) × I, ℂ × ℂ) :=
      ⟨fun r ↦ (1 - (r.2 : ℝ)) • r.1.1 +
          (r.2 : ℝ) • (r.1.2.1, (α (toCircle r.1.2) : ℂ)),
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (continuous_fst.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_snd).smul
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_subtype_val.comp
                ((α.comp toCircle).continuous.comp (continuous_snd.comp continuous_fst)))))⟩
    have hγ1 : ∀ q : (ℂ × ℂ) × (f '' B),
        γRaw.curry q 1 = ((toCircle q.2 : ℂ), (α (toCircle q.2) : ℂ)) := fun q ↦ by
      simp [γRaw]
      rfl
    let s : C((ℂ × ℂ) × (f '' B), TauCeti.RelativePathSpace (ℂ × ℂ) B) :=
      ⟨fun q ↦ ⟨γRaw.curry q, ⟨toCircle q.2, hγ1 q⟩⟩,
        γRaw.curry.continuous.subtype_mk _⟩
    have hs : (pavesicTargetedEndpoints f B).comp s = ContinuousMap.id _ :=
      ContinuousMap.ext fun q ↦ Prod.ext
        (by simp [pavesicTargetedEndpoints_apply, s, γRaw])
        (Subtype.ext (by simp [pavesicTargetedEndpoints_apply, s, γRaw, f, toCircle]))
    rw [pavesicTargetedTC_def, TauCeti.sectionalCategory_eq_zero_iff]
    exact ⟨s, hs ▸ Homotopic.refl _⟩
  have hg_ne0 : pavesicTargetedTC g B ≠ 0 := by
    intro hg0
    rw [pavesicTargetedTC_def, TauCeti.sectionalCategory_eq_zero_iff] at hg0
    obtain ⟨s, ⟨H⟩⟩ := hg0
    have hv_mem : ∀ v : Circle, (v : ℂ) ∈ g '' B := fun v ↦ by
      obtain ⟨u, hu⟩ := hα_surj v
      exact ⟨((u : ℂ), (α u : ℂ)), ⟨u, rfl⟩, congrArg Subtype.val hu⟩
    let q : C(Circle, (ℂ × ℂ) × (g '' B)) :=
      ⟨fun v ↦ ((0, 0), ⟨(v : ℂ), hv_mem v⟩),
        continuous_const.prodMk (continuous_subtype_val.subtype_mk hv_mem)⟩
    have hg_mem_circle : ∀ y ∈ g '' B, y ∈ Submonoid.unitSphere ℂ := by
      rintro y ⟨_, ⟨u, rfl⟩, rfl⟩
      exact (α u).2
    have hu_mem : ∀ v : Circle, ((s (q v)).1 1).1 ∈ Submonoid.unitSphere ℂ := fun v ↦ by
      obtain ⟨u₀, hu₀⟩ := (s (q v)).2
      have h1 : ((s (q v)).1 1).1 = (u₀ : ℂ) := congrArg Prod.fst hu₀
      rw [h1]
      exact u₀.2
    let u : C(Circle, Circle) :=
      ⟨fun v ↦ ⟨((s (q v)).1 1).1, hu_mem v⟩,
        (continuous_fst.comp ((continuous_eval_const 1).comp
          (continuous_subtype_val.comp (s.comp q).continuous))).subtype_mk hu_mem⟩
    have hα_eq : ∀ v : Circle, (α (u v) : ℂ) = g ((s (q v)).1 1) := fun v ↦ by
      obtain ⟨u₀, hu₀⟩ := (s (q v)).2
      have hu_eq : u v = u₀ := Subtype.ext (congrArg Prod.fst hu₀)
      have h2 : g ((s (q v)).1 1) = (α u₀ : ℂ) := congrArg Prod.snd hu₀
      rw [hu_eq, h2]
    have hhom : (α.comp u).Homotopic (ContinuousMap.id Circle) :=
      ⟨{ toFun := fun r ↦ ⟨(H (r.1, q r.2)).2.1, hg_mem_circle _ (H (r.1, q r.2)).2.2⟩
         continuous_toFun :=
           (continuous_subtype_val.comp (continuous_snd.comp (H.continuous.comp
             (continuous_fst.prodMk (q.continuous.comp continuous_snd))))).subtype_mk _
         map_zero_left := fun v ↦ by
           apply Subtype.ext
           have h0 := congrArg (fun p : (ℂ × ℂ) × (g '' B) ↦ p.2.1) (H.apply_zero (q v))
           change (H (0, q v)).2.1 = g ((s (q v)).1 1) at h0
           change (H (0, q v)).2.1 = (α (u v) : ℂ)
           rw [h0, ← hα_eq v]
         map_one_left := fun v ↦ by
           apply Subtype.ext
           exact congrArg (fun p : (ℂ × ℂ) × (g '' B) ↦ p.2.1) (H.apply_one (q v)) }⟩
    let φ : C(Circle, ℝ) :=
      ⟨fun z ↦ Real.pi * (u z : ℂ).re,
        continuous_const.mul (continuous_re.comp (continuous_subtype_val.comp u.continuous))⟩
    have hcomp_eq : α.comp u = Circle.exp.comp φ := ContinuousMap.ext fun _ ↦ rfl
    rw [hcomp_eq] at hhom
    obtain ⟨y₀, hnull⟩ := nullhomotopic_circle_exp_comp φ
    exact not_nullhomotopic_id_circle ⟨y₀, hhom.symm.trans hnull⟩
  refine ⟨f, g, B, hf, hg, hfg, himg, ?_⟩
  rw [hf0]
  exact hg_ne0.symm

/-- **Counterexample to Proposition 3.3 under mere `InjOn`**: `g : ℝ³ → ℝ²` is
injective on `f(B)` (`Set.InjOn g (f '' B)`), yet `TC^P(g ∘ f, B) = 0 < TC^P(f, B)`. -/
theorem exists_injOn_pavesicTargetedTC_gt_comp_left :
    ∃ (f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ)) (g : C(ℝ × ℝ × ℝ, ℝ × ℝ)) (B : Set (ℝ × ℝ × ℝ)),
      Set.InjOn g (f '' B) ∧
      pavesicTargetedTC (g.comp f) B < pavesicTargetedTC f B := by
  let B₁ : Set (ℝ × ℝ × ℝ) :=
    {p : ℝ × ℝ × ℝ | p.2.1 = 0 ∧ p.2.2 = 1 ∧ 0 ≤ p.1 ∧ p.1 ≤ 2 * Real.pi}
  let B₂ : Set (ℝ × ℝ × ℝ) :=
    {p : ℝ × ℝ × ℝ | p.2.2 = 0 ∧ p.1 ^ 2 + p.2.1 ^ 2 < 1}
  let B : Set (ℝ × ℝ × ℝ) := B₁ ∪ B₂
  let clamp : ℝ → ℝ := fun r ↦ max 0 (min 1 r)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  let f : C(ℝ × ℝ × ℝ, ℝ × ℝ × ℝ) :=
    { toFun := fun p ↦
        ((1 - clamp p.2.2) * p.1 + clamp p.2.2 * Real.cos p.1,
         (1 - clamp p.2.2) * p.2.1 + clamp p.2.2 * Real.sin p.1,
         p.2.2)
      continuous_toFun := by
        have hp1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.1) := continuous_fst
        have hp21 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := continuous_fst.comp continuous_snd
        have hp22 : Continuous (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := continuous_snd.comp continuous_snd
        have hc : Continuous (fun p : ℝ × ℝ × ℝ ↦ clamp p.2.2) := hclamp_cont.comp hp22
        exact (((continuous_const.sub hc).mul hp1).add
            (hc.mul (Real.continuous_cos.comp hp1))).prodMk
          ((((continuous_const.sub hc).mul hp21).add
              (hc.mul (Real.continuous_sin.comp hp1))).prodMk hp22) }
  let g : C(ℝ × ℝ × ℝ, ℝ × ℝ) :=
    ⟨fun p ↦ (p.1, p.2.1), continuous_fst.prodMk (continuous_fst.comp continuous_snd)⟩
  have hcl0 : clamp 0 = 0 := by norm_num [clamp]
  have hcl1 : clamp 1 = 1 := by norm_num [clamp]
  have hinj : Set.InjOn g (f '' B) := by
    rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ hg_eq
    have h1 : (f p₁).1 = (f p₂).1 := congrArg (fun p : ℝ × ℝ ↦ p.1) hg_eq
    have h2 : (f p₁).2.1 = (f p₂).2.1 := congrArg (fun p : ℝ × ℝ ↦ p.2) hg_eq
    rcases hp₁ with ⟨_, hz₁, _, _⟩ | ⟨hz₁, hd₁⟩ <;>
      rcases hp₂ with ⟨_, hz₂, _, _⟩ | ⟨hz₂, hd₂⟩
    · refine Prod.ext h1 (Prod.ext h2 ?_)
      simp [f, hz₁, hz₂]
    · exfalso
      have hs₁ : (f p₁).1 ^ 2 + (f p₁).2.1 ^ 2 = 1 := by
        simp [f, hz₁, hcl1, Real.cos_sq_add_sin_sq]
      have hs₂ : (f p₂).1 ^ 2 + (f p₂).2.1 ^ 2 < 1 := by
        simpa [f, hz₂, hcl0] using hd₂
      rw [h1, h2] at hs₁
      linarith
    · exfalso
      have hs₁ : (f p₁).1 ^ 2 + (f p₁).2.1 ^ 2 < 1 := by
        simpa [f, hz₁, hcl0] using hd₁
      have hs₂ : (f p₂).1 ^ 2 + (f p₂).2.1 ^ 2 = 1 := by
        simp [f, hz₂, hcl1, Real.cos_sq_add_sin_sq]
      rw [h1, h2] at hs₁
      linarith
    · refine Prod.ext h1 (Prod.ext h2 ?_)
      simp [f, hz₁, hz₂]
  have h0_mem : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) ∈ B := Or.inr ⟨rfl, by norm_num⟩
  have hgf0 : (g.comp f) (0, 0, 0) = (0, 0) := by simp [g, f, hcl0]
  have hstar : ∀ (y : ((g.comp f) '' B : Set (ℝ × ℝ))) (t : I),
      (t : ℝ) • y.1 ∈ (g.comp f) '' B := by
    intro ⟨y, p, hp, hpy⟩ t
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
    · have ht1' : (t : ℝ) = 1 := ht1
      rw [ht1', one_smul]
      exact ⟨p, hp, hpy⟩
    · have hysq : y.1 ^ 2 + y.2 ^ 2 ≤ 1 := by
        rw [← hpy]
        rcases hp with ⟨_, hz, _, _⟩ | ⟨hz, hdisk⟩
        · simp [g, f, hz, hcl1, Real.cos_sq_add_sin_sq]
        · simpa [g, f, hz, hcl0] using hdisk.le
      have htsq : (t : ℝ) ^ 2 < 1 := by nlinarith [t.2.1]
      have hsmul_disk : ((t : ℝ) * y.1) ^ 2 + ((t : ℝ) * y.2) ^ 2 < 1 := by
        calc ((t : ℝ) * y.1) ^ 2 + ((t : ℝ) * y.2) ^ 2
            = (t : ℝ) ^ 2 * (y.1 ^ 2 + y.2 ^ 2) := by ring
          _ ≤ (t : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left hysq (sq_nonneg _)
          _ < 1 := by linarith
      refine ⟨((t : ℝ) * y.1, (t : ℝ) * y.2, 0), Or.inr ⟨rfl, hsmul_disk⟩, ?_⟩
      ext <;> simp [g, f, hcl0]
  let pathRaw : C(((ℝ × ℝ × ℝ) × ((g.comp f) '' B)) × I, ℝ × ℝ × ℝ) :=
    ⟨fun r ↦ (1 - (r.2 : ℝ)) • r.1.1,
      (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_fst.comp continuous_fst)⟩
  have hpath1 : ∀ q : (ℝ × ℝ × ℝ) × ((g.comp f) '' B),
      pathRaw.curry q 1 = (0, 0, 0) := fun q ↦ by
    ext <;> simp [pathRaw]
  let s_gf : C((ℝ × ℝ × ℝ) × ((g.comp f) '' B),
      TauCeti.RelativePathSpace (ℝ × ℝ × ℝ) B) :=
    ⟨fun q ↦ ⟨pathRaw.curry q, hpath1 q ▸ h0_mem⟩,
      pathRaw.curry.continuous.subtype_mk _⟩
  have hgf_zero : pavesicTargetedTC (g.comp f) B = 0 := by
    rw [pavesicTargetedTC_def, TauCeti.sectionalCategory_eq_zero_iff]
    refine ⟨s_gf, ⟨{
      toFun := fun r ↦ (r.2.1, ⟨(r.1 : ℝ) • r.2.2.1, hstar r.2.2 r.1⟩)
      continuous_toFun :=
        (continuous_fst.comp continuous_snd).prodMk
          (((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)
      map_zero_left := fun q ↦ Prod.ext (by change q.1 = pathRaw.curry q 0; simp [pathRaw])
        (Subtype.ext (by
          change (0 : ℝ) • q.2.1 = (g.comp f) (pathRaw.curry q 1)
          rw [zero_smul, hpath1 q, hgf0]
          rfl))
      map_one_left := fun q ↦ Prod.ext rfl (Subtype.ext (by simp)) }⟩⟩
  have hf_pos : 0 < pavesicTargetedTC f B := by
    rw [pos_iff_ne_zero]
    intro hf0
    rw [pavesicTargetedTC_def, TauCeti.sectionalCategory_eq_zero_iff] at hf0
    obtain ⟨s, ⟨H⟩⟩ := hf0
    have hu_img : ∀ u : Circle, ((u : ℂ).re, (u : ℂ).im, (1 : ℝ)) ∈ f '' B := fun u ↦ by
      let θ' : ℝ := (u : ℂ).arg
      have hθ' : θ' ∈ Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc (u : ℂ)
      let θ : ℝ := if 0 ≤ θ' then θ' else θ' + 2 * Real.pi
      have hθ_nonneg : 0 ≤ θ := by
        dsimp [θ]
        split_ifs with h
        · exact h
        · linarith [hθ'.1, Real.pi_pos]
      have hθ_le : θ ≤ 2 * Real.pi := by
        dsimp [θ]
        split_ifs with h
        · linarith [hθ'.2, Real.pi_pos]
        · linarith [hθ'.2]
      have hnorm : ‖(u : ℂ)‖ = 1 := by
        have hu2 := u.2
        rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm] at hu2
        exact hu2
      have hre_im : (u : ℂ) = ↑(Real.cos θ) + ↑(Real.sin θ) * Complex.I := by
        have hexp := Complex.norm_mul_exp_arg_mul_I (u : ℂ)
        rw [hnorm, Complex.ofReal_one, one_mul, Complex.exp_mul_I] at hexp
        have hcos : Real.cos θ = Real.cos θ' := by
          dsimp [θ]; split_ifs <;> [rfl; exact Real.cos_add_two_pi θ']
        have hsin : Real.sin θ = Real.sin θ' := by
          dsimp [θ]; split_ifs <;> [rfl; exact Real.sin_add_two_pi θ']
        rw [hcos, hsin, Complex.ofReal_cos, Complex.ofReal_sin]
        exact hexp.symm
      refine ⟨(θ, 0, 1), Or.inl ⟨rfl, rfl, hθ_nonneg, hθ_le⟩, ?_⟩
      have hre : Real.cos θ = (u : ℂ).re := by
        have h := congrArg Complex.re hre_im
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero] at h
        exact h.symm
      have him : Real.sin θ = (u : ℂ).im := by
        have h := congrArg Complex.im hre_im
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
          zero_add] at h
        exact h.symm
      simp [f, hcl1, hre, him]
    let q : C(Circle, (ℝ × ℝ × ℝ) × (f '' B)) :=
      ⟨fun u ↦ ((0, 0, 0), ⟨((u : ℂ).re, (u : ℂ).im, 1), hu_img u⟩),
        continuous_const.prodMk
          (((continuous_re.comp continuous_subtype_val).prodMk
            ((continuous_im.comp continuous_subtype_val).prodMk continuous_const)).subtype_mk _)⟩
    have hfb_z : ∀ w ∈ f '' B, w.2.2 = 0 ∨ w.2.2 = 1 := by
      rintro w ⟨p, hp, rfl⟩
      rcases hp with ⟨_, hz, _, _⟩ | ⟨hz, _⟩
      · exact Or.inr (by simp [f, hz])
      · exact Or.inl (by simp [f, hz])
    have hfb_circle : ∀ w ∈ f '' B, w.2.2 = 1 → w.1 ^ 2 + w.2.1 ^ 2 = 1 := by
      rintro w ⟨p, hp, rfl⟩ hw1
      rcases hp with ⟨_, hz, _, _⟩ | ⟨hz, _⟩
      · simp [f, hz, hcl1, Real.cos_sq_add_sin_sq]
      · exfalso
        simp [f, hz] at hw1
    have hH_z : ∀ (t : I) (u : Circle), (H (t, q u)).2.1.2.2 = 1 := by
      intro t u
      let φ : C(I, ℝ) :=
        ⟨fun r ↦ (H (r, q u)).2.1.2.2,
          continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp (H.continuous.comp (continuous_id.prodMk continuous_const)))))⟩
      have hφ1 : φ 1 = 1 := by
        change (H (1, q u)).2.1.2.2 = 1
        rw [H.apply_one (q u)]
        rfl
      rcases hfb_z (H (t, q u)).2.1 (H (t, q u)).2.2 with h0 | h1
      · exfalso
        have hivt : (1 / 2 : ℝ) ∈ Icc (φ t) (φ 1) := by
          change (1 / 2 : ℝ) ∈ Icc (H (t, q u)).2.1.2.2 (φ 1)
          rw [h0, hφ1]
          exact ⟨by norm_num, by norm_num⟩
        obtain ⟨r, _, hr⟩ :=
          intermediate_value_Icc (show t ≤ 1 from t.2.2) φ.continuous.continuousOn hivt
        rcases hfb_z (H (r, q u)).2.1 (H (r, q u)).2.2 with hr0 | hr1
        · change (H (r, q u)).2.1.2.2 = 1 / 2 at hr
          linarith
        · change (H (r, q u)).2.1.2.2 = 1 / 2 at hr
          linarith
      · exact h1
    have hH_mem_circle : ∀ (t : I) (u : Circle),
        ↑(H (t, q u)).2.1.1 + ↑(H (t, q u)).2.1.2.1 * Complex.I ∈
          Submonoid.unitSphere ℂ := fun t u ↦ by
      rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm,
        Complex.norm_eq_sqrt_sq_add_sq]
      have hre : (↑(H (t, q u)).2.1.1 + ↑(H (t, q u)).2.1.2.1 * Complex.I : ℂ).re =
          (H (t, q u)).2.1.1 := by simp
      have him : (↑(H (t, q u)).2.1.1 + ↑(H (t, q u)).2.1.2.1 * Complex.I : ℂ).im =
          (H (t, q u)).2.1.2.1 := by simp
      rw [hre, him, hfb_circle _ (H (t, q u)).2.2 (hH_z t u), Real.sqrt_one]
    let θMap : C(Circle, ℝ) :=
      ⟨fun u ↦ ((s (q u)).1 1).1,
        continuous_fst.comp ((continuous_eval_const 1).comp
          (continuous_subtype_val.comp (s.comp q).continuous))⟩
    have hs_eq : ∀ u : Circle,
        (H (0, q u)).2.1.1 = Real.cos (θMap u) ∧
        (H (0, q u)).2.1.2.1 = Real.sin (θMap u) := fun u ↦ by
      have h0 := congrArg (fun p : (ℝ × ℝ × ℝ) × (f '' B) ↦ p.2.1) (H.apply_zero (q u))
      change (H (0, q u)).2.1 = f ((s (q u)).1 1) at h0
      have hz1 : ((s (q u)).1 1).2.2 = 1 := by
        have hz := hH_z 0 u
        rw [h0] at hz
        exact hz
      rcases (s (q u)).2 with ⟨_, hz, _, _⟩ | ⟨hz, _⟩
      · rw [h0]
        simp [f, hz, hcl1, θMap]
      · exfalso
        linarith
    have hhom : (Circle.exp.comp θMap).Homotopic (ContinuousMap.id Circle) :=
      ⟨{ toFun := fun r ↦
           ⟨↑(H (r.1, q r.2)).2.1.1 + ↑(H (r.1, q r.2)).2.1.2.1 * Complex.I,
             hH_mem_circle r.1 r.2⟩
         continuous_toFun := by
           have hH21 : Continuous (fun r : I × Circle ↦ (H (r.1, q r.2)).2.1) :=
             continuous_subtype_val.comp (continuous_snd.comp (H.continuous.comp
               (continuous_fst.prodMk (q.continuous.comp continuous_snd))))
           exact ((Complex.continuous_ofReal.comp (continuous_fst.comp hH21)).add
             ((Complex.continuous_ofReal.comp
               (continuous_fst.comp (continuous_snd.comp hH21))).mul continuous_const)).subtype_mk _
         map_zero_left := fun u ↦ by
           apply Subtype.ext
           have hcoe : (Circle.exp (θMap u) : ℂ) =
               ↑(Real.cos (θMap u)) + ↑(Real.sin (θMap u)) * Complex.I := by
             rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
           change ↑(H (0, q u)).2.1.1 + ↑(H (0, q u)).2.1.2.1 * Complex.I =
             (Circle.exp (θMap u) : ℂ)
           rw [hcoe, (hs_eq u).1, (hs_eq u).2]
         map_one_left := fun u ↦ by
           apply Subtype.ext
           have h1 := congrArg (fun p : (ℝ × ℝ × ℝ) × (f '' B) ↦ p.2.1) (H.apply_one (q u))
           change (H (1, q u)).2.1 = ((u : ℂ).re, (u : ℂ).im, 1) at h1
           have hre : (H (1, q u)).2.1.1 = (u : ℂ).re := congrArg Prod.fst h1
           have him : (H (1, q u)).2.1.2.1 = (u : ℂ).im :=
             congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h1
           change ↑(H (1, q u)).2.1.1 + ↑(H (1, q u)).2.1.2.1 * Complex.I = (u : ℂ)
           rw [hre, him, Complex.re_add_im] }⟩
    obtain ⟨y₀, hnull⟩ := nullhomotopic_circle_exp_comp θMap
    exact not_nullhomotopic_id_circle ⟨y₀, hhom.symm.trans hnull⟩
  refine ⟨f, g, B, hinj, ?_⟩
  rw [hgf_zero]
  exact hf_pos

private theorem shortRelativeTC_mono {X : Type*} [TopologicalSpace X] {B₁ B₂ : Set X}
    (h : B₁ ⊆ B₂) : shortRelativeTC X B₁ ≤ shortRelativeTC X B₂ := by
  rw [shortRelativeTC_def, shortRelativeTC_def, TauCeti.relativeTopologicalComplexity_def,
    TauCeti.relativeTopologicalComplexity_def, TauCeti.sectionalCategory_def,
    TauCeti.sectionalCategory_def]
  let inclB : C(X × B₁, X × B₂) :=
    ⟨fun p ↦ (p.1, ⟨p.2.1, h p.2.2⟩),
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)⟩
  have hle_count : TauCeti.sectionalCategoryCount (TauCeti.relativePathEndpoints X B₁) univ ≤
      TauCeti.sectionalCategoryCount (TauCeti.relativePathEndpoints X B₂) univ := by
    refine le_iInf fun n ↦ le_iInf fun ⟨c⟩ ↦ ?_
    refine iInf_le_of_le n <| iInf_le_of_le
      ⟨{ opens := fun i ↦ Opens.comap inclB (c.opens i)
         subset_iUnion := fun p _ ↦ by
           obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (inclB p)))
           exact mem_iUnion.mpr ⟨i, hi⟩
         hasHomotopySection := fun i ↦ ?_ }⟩ le_rfl
    obtain ⟨s, hs⟩ :=
      ((TauCeti.isHurewiczFibration_relativePathEndpoints X B₂).hasHomotopySectionOn_iff _).mp
        (c.hasHomotopySection i)
    rw [(TauCeti.isHurewiczFibration_relativePathEndpoints X B₁).hasHomotopySectionOn_iff]
    let V := Opens.comap inclB (c.opens i)
    let projV : C(V, c.opens i) := ⟨fun v ↦ ⟨inclB v.1, v.2⟩, by fun_prop⟩
    have hmem : ∀ v : V, (s (projV v)).1 1 ∈ B₁ := fun v ↦ by
      have h1 : ((s (projV v)).1 1 : X) = v.1.2.1 :=
        congrArg (fun q : X × B₂ ↦ q.2.1) (ContinuousMap.congr_fun hs (projV v))
      exact h1 ▸ v.1.2.2
    refine ⟨⟨fun v ↦ ⟨(s (projV v)).1, hmem v⟩,
        (continuous_subtype_val.comp (s.comp projV).continuous).subtype_mk hmem⟩,
      ContinuousMap.ext fun v ↦ ?_⟩
    have h0 : (s (projV v)).1 0 = v.1.1 :=
      congrArg Prod.fst (ContinuousMap.congr_fun hs (projV v))
    have h1 : (s (projV v)).1 1 = v.1.2.1 :=
      congrArg (fun q : X × B₂ ↦ q.2.1) (ContinuousMap.congr_fun hs (projV v))
    exact Prod.ext h0 (Subtype.ext h1)
  exact tsub_le_tsub_right hle_count 1

/-- **Counterexample to Section 6 remark (line 639)**: for `f = id_{Circle}` and `B = {1, -1}`,
`TC_2(f, B) = ⊤ ≠ 1 = TC^S(f, B)`. -/
theorem exists_higherTargetedMapTC_two_ne_scottTargetedTC :
    ∃ (f : C(Circle, Circle)) (B : Set Circle),
      higherTargetedMapTC 2 f B ≠ scottTargetedTC f B := by
  let B : Set Circle := {(1 : Circle), (-1 : Circle)}
  refine ⟨ContinuousMap.id Circle, B, ?_⟩
  have hS : scottTargetedTC (ContinuousMap.id Circle) B = 1 := by
    rw [scottTargetedTC_id_eq]
    refine le_antisymm ?_ ?_
    · rw [shortRelativeTC_def, ← TauCeti.topologicalComplexity_circle,
        ← TauCeti.relativeTopologicalComplexity_univ_eq, ← shortRelativeTC_def]
      exact shortRelativeTC_mono (subset_univ B)
    · rw [shortRelativeTC_def, ← normalizedLSCategory_circle_eq_one,
        ← TauCeti.relativeTopologicalComplexity_singleton_eq_normalizedLSCategory (1 : Circle),
        ← shortRelativeTC_def]
      exact shortRelativeTC_mono (singleton_subset_iff.mpr (mem_insert _ _))
  have hcount_top : homotopicDistanceCount
      (fun i : Fin 2 ↦ (pairRestrictedMap (ContinuousMap.id Circle) B).comp
        (higherTargetedProj 2 Circle B i)) = ⊤ := by
    rw [homotopicDistanceCount_def, iInf_eq_top]
    intro n
    rw [iInf_eq_top]
    rintro ⟨c⟩
    let b₀ : B := ⟨1, mem_insert _ _⟩
    let b₁ : B := ⟨-1, mem_insert_of_mem _ (mem_singleton _)⟩
    let p₀ : (Fin 2 → Circle) × (Fin 2 → B) :=
      (fun _ ↦ 1, ![b₀, b₁])
    obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ p₀))
    obtain ⟨H⟩ := c.pairwise_homotopic i 0 1
    let u₀ : c.opens i := ⟨p₀, hi⟩
    have hpath0 : H (0, u₀) =
        ((pairRestrictedMap (ContinuousMap.id Circle) B).comp
          (higherTargetedProj 2 Circle B 0)) p₀ :=
      H.apply_zero u₀
    have hpath1 : H (1, u₀) =
        ((pairRestrictedMap (ContinuousMap.id Circle) B).comp
          (higherTargetedProj 2 Circle B 1)) p₀ :=
      H.apply_one u₀
    have hconn : Joined ((1 : Circle), (⟨1, ⟨1, mem_insert _ _, rfl⟩⟩ :
        ((ContinuousMap.id Circle) '' B : Set Circle)))
        ((1 : Circle), (⟨-1, ⟨-1, mem_insert_of_mem _ (mem_singleton _), rfl⟩⟩ :
        ((ContinuousMap.id Circle) '' B : Set Circle))) := by
      refine ⟨{
        toFun := fun t ↦ H (t, u₀)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := hpath0
        target' := hpath1 }⟩
    obtain ⟨γ⟩ := hconn.map continuous_snd
    let reMap : C(((ContinuousMap.id Circle) '' B : Set Circle), ℝ) :=
      ⟨fun q ↦ (q.1 : ℂ).re,
        continuous_re.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
    let gPath : C(I, ℝ) := reMap.comp γ.toContinuousMap
    have hg0 : gPath 0 = 1 := by
      change ((γ 0).1 : ℂ).re = 1
      rw [γ.source]
      simp
    have hg1 : gPath 1 = -1 := by
      change ((γ 1).1 : ℂ).re = -1
      rw [γ.target]
      simp
    have hivt : (0 : ℝ) ∈ Icc (gPath 1) (gPath 0) := by
      rw [hg0, hg1]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' zero_le_one gPath.continuous.continuousOn hivt
    obtain ⟨z, hzB, hz_eq⟩ := (γ t).2
    have hgt_eq : gPath t = (z : ℂ).re := by
      change ((γ t).1 : ℂ).re = (z : ℂ).re
      rw [← hz_eq]
      rfl
    rcases hzB with rfl | rfl
    · simp [hgt_eq] at ht
    · simp [hgt_eq] at ht
  have h2 : higherTargetedMapTC 2 (ContinuousMap.id Circle) B = ⊤ := by
    rw [higherTargetedMapTC_def, homotopicDistance_def, hcount_top]
    rfl
  rw [h2, hS]
  exact ENat.top_ne_natCast 1

/-- **Counterexample to Section 6 remark (line 640)**: `TC_2(id_{Circle}, ∅) = 0 ≠ 1 =
TC_2(id_{Circle})`. -/
theorem exists_empty_target_higherTargetedMapTC_ne_higherMapTC :
    ∃ (n : ℕ) (f : C(Circle, Circle)),
      higherTargetedMapTC n f ∅ = 0 ∧
      higherTargetedMapTC n f ∅ ≠ ⊤ ∧
      higherTargetedMapTC n f ∅ ≠ higherMapTC n f := by
  refine ⟨2, ContinuousMap.id Circle, higherTargetedMapTC_empty 2 _, by simp, ?_⟩
  rw [higherTargetedMapTC_empty, higherMapTC_two_eq_scottMapTC, scottMapTC_circle_id_eq_one]
  exact zero_ne_one

/-- **Counterexample to Section 6 remark (line 652)**: `f = const Circle (0 : ℂ)` and
`g = subtypeVal : C(Circle, ℂ)` are homotopic maps, yet `TC_2(f, univ) = 0 ≠ TC_2(g, univ)`. -/
theorem exists_homotopic_maps_higherTargetedMapTC_ne :
    ∃ (n : ℕ) (f g : C(Circle, ℂ)) (B : Set Circle),
      f.Homotopic g ∧ higherTargetedMapTC n f B ≠ higherTargetedMapTC n g B := by
  let f : C(Circle, ℂ) := ContinuousMap.const Circle 0
  let g : C(Circle, ℂ) := ContinuousMap.subtypeVal _
  refine ⟨2, f, g, univ, ?_, ?_⟩
  · obtain ⟨z₀, ⟨Hz⟩⟩ := id_nullhomotopic ℂ
    have hf0 : f.Homotopy (ContinuousMap.const Circle z₀) := Hz.compContinuousMap f
    have hg0 : (ContinuousMap.const Circle z₀).Homotopy g := Hz.symm.compContinuousMap g
    exact ⟨hf0.trans hg0⟩
  · have hf0 : higherTargetedMapTC 2 f univ = 0 := by
      rw [higherTargetedMapTC_def, homotopicDistance_eq_zero_iff]
      intro i j
      refine ⟨{
        toFun := fun p ↦ ((0 : ℂ), ⟨0, ⟨1, mem_univ _, rfl⟩⟩)
        continuous_toFun := continuous_const
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }⟩
    have hg_ne0 : higherTargetedMapTC 2 g univ ≠ 0 := by
      intro hg0
      rw [higherTargetedMapTC_def, homotopicDistance_eq_zero_iff] at hg0
      obtain ⟨H⟩ := hg0 0 1
      let projCircle : C(ℂ × (g '' (univ : Set Circle)), Circle) :=
        { toFun := fun q ↦ ⟨q.2.1, by
            obtain ⟨z, _, hz⟩ := q.2.2
            rw [← hz]
            exact z.2⟩
          continuous_toFun :=
            (continuous_subtype_val.comp continuous_snd).subtype_mk fun q ↦ by
              change (q.2.1 : ℂ) ∈ Submonoid.unitSphere ℂ
              obtain ⟨z, _, hz⟩ := q.2.2; rw [← hz]; exact z.2 }
      let diag : C(Circle × Circle, (Fin 2 → Circle) × (Fin 2 → (univ : Set Circle))) :=
        ⟨fun q ↦ (fun _ ↦ 1, ![⟨q.1, mem_univ _⟩, ⟨q.2, mem_univ _⟩]), by
          refine continuous_const.prodMk (continuous_pi fun i ↦ ?_)
          fin_cases i <;>
            [exact continuous_fst.subtype_mk _; exact continuous_snd.subtype_mk _]⟩
      have hfst_snd : (ContinuousMap.fst : C(Circle × Circle, Circle)).Homotopic
          ContinuousMap.snd :=
        ⟨{
          toFun := fun p ↦ projCircle (H (p.1, diag p.2))
          continuous_toFun := projCircle.continuous.comp
            (H.continuous.comp (continuous_fst.prodMk (diag.continuous.comp continuous_snd)))
          map_zero_left := fun q ↦ by
            apply Subtype.ext
            change (H (0, diag q)).2.1 = (q.1 : ℂ)
            have h0 := congrArg (fun r : ℂ × (g '' (univ : Set Circle)) ↦ r.2.1)
              (H.apply_zero (diag q))
            simp only [ContinuousMap.comp_apply, higherTargetedProj_apply, diag, g] at h0
            exact h0
          map_one_left := fun q ↦ by
            apply Subtype.ext
            change (H (1, diag q)).2.1 = (q.2 : ℂ)
            have h1 := congrArg (fun r : ℂ × (g '' (univ : Set Circle)) ↦ r.2.1)
              (H.apply_one (diag q))
            simp only [ContinuousMap.comp_apply, higherTargetedProj_apply, diag, g] at h1
            exact h1 }⟩
      have htc0 : TauCeti.topologicalComplexity Circle = 0 := by
        have hsc0 : scottMapTC (ContinuousMap.id Circle) = 0 := by
          rw [scottMapTC_eq_homotopicDistance₂, homotopicDistance₂_eq_zero_iff]
          exact hfst_snd
        have hle : TauCeti.topologicalComplexity Circle ≤ scottMapTC (ContinuousMap.id Circle) := by
          rw [TauCeti.topologicalComplexity_circle, scottMapTC_circle_id_eq_one]
        rw [hsc0, nonpos_iff_eq_zero] at hle
        exact hle
      rw [TauCeti.topologicalComplexity_circle] at htc0
      exact one_ne_zero htc0
    rw [hf0]
    exact hg_ne0.symm

/-! ### Finite Topological Circle `K(S¹)` Counterexample to Proposition 3.4 -/

private inductive FiniteCircle
  | a₀
  | a₁
  | b₀
  | b₁
  deriving DecidableEq

private def finiteCircleEquivFin4 : FiniteCircle ≃ Fin 4 where
  toFun
    | .a₀ => 0
    | .a₁ => 1
    | .b₀ => 2
    | .b₁ => 3
  invFun
    | 0 => .a₀
    | 1 => .a₁
    | 2 => .b₀
    | 3 => .b₁
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

private instance : Fintype FiniteCircle :=
  Fintype.ofEquiv (Fin 4) finiteCircleEquivFin4.symm

private instance : Nonempty FiniteCircle := ⟨.a₀⟩

private def fcLe (x y : FiniteCircle) : Prop :=
  x = y ∨ ((x = .a₀ ∨ x = .a₁) ∧ (y = .b₀ ∨ y = .b₁))

private lemma fcLe_refl (x : FiniteCircle) : fcLe x x :=
  Or.inl rfl

private lemma fcLe_trans {x y z : FiniteCircle} (hxy : fcLe x y) (hyz : fcLe y z) :
    fcLe x z := by
  rcases hxy with rfl | ⟨hx, hy⟩
  · exact hyz
  · rcases hyz with rfl | ⟨hy', _⟩
    · exact Or.inr ⟨hx, hy⟩
    · exfalso
      rcases hy with rfl | rfl <;> rcases hy' with h | h <;> cases h

private instance : TopologicalSpace FiniteCircle where
  IsOpen U := ∀ x ∈ U, ∀ y, fcLe x y → y ∈ U
  isOpen_univ := fun _ _ _ _ ↦ mem_univ _
  isOpen_inter := fun _ _ hs ht x hx y hxy ↦ ⟨hs x hx.1 y hxy, ht x hx.2 y hxy⟩
  isOpen_sUnion := fun _ hS x hx y hxy ↦
    let ⟨U, hUS, hxU⟩ := hx
    ⟨U, hUS, hS U hUS x hxU y hxy⟩

private lemma finiteCircle_isOpen_iff {U : Set FiniteCircle} :
    IsOpen U ↔ ∀ x ∈ U, ∀ y, fcLe x y → y ∈ U :=
  Iff.rfl

private lemma isOpen_singleton_b (b : FiniteCircle) (hb : b = .b₀ ∨ b = .b₁) :
    IsOpen ({b} : Set FiniteCircle) := by
  rw [finiteCircle_isOpen_iff]
  intro x hx y hxy
  rw [mem_singleton_iff] at hx ⊢
  subst hx
  rcases hxy with rfl | ⟨h | h, _⟩
  · rfl
  · rcases hb with rfl | rfl <;> cases h
  · rcases hb with rfl | rfl <;> cases h

private lemma isOpen_fcCone (a : FiniteCircle) :
    IsOpen ({a, FiniteCircle.b₀, FiniteCircle.b₁} : Set FiniteCircle) := by
  rw [finiteCircle_isOpen_iff]
  intro x hx y hxy
  rcases hxy with rfl | ⟨_, rfl | rfl⟩
  · exact hx
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private lemma isClosed_singleton_a (a : FiniteCircle) (ha : a = .a₀ ∨ a = .a₁) :
    IsClosed ({a} : Set FiniteCircle) := by
  rw [← isOpen_compl_iff, finiteCircle_isOpen_iff]
  intro x hx y hxy hy
  rw [mem_compl_iff, mem_singleton_iff] at hx
  rw [mem_singleton_iff] at hy
  subst hy
  rcases hxy with rfl | ⟨_, h | h⟩
  · exact hx rfl
  · rcases ha with rfl | rfl <;> cases h
  · rcases ha with rfl | rfl <;> cases h

private lemma fcLe_iff_mem_closure (x y : FiniteCircle) :
    fcLe x y ↔ x ∈ closure ({y} : Set FiniteCircle) := by
  constructor
  · intro hxy
    rw [mem_closure_iff]
    intro U hU hxU
    exact ⟨y, finiteCircle_isOpen_iff.mp hU x hxU y hxy, mem_singleton y⟩
  · intro hx
    rw [mem_closure_iff] at hx
    let U : Set FiniteCircle := {z | fcLe x z}
    have hU : IsOpen U := finiteCircle_isOpen_iff.mpr fun _ hz _ hzw ↦ fcLe_trans hz hzw
    obtain ⟨w, hwU, hwy⟩ := hx U hU (fcLe_refl x)
    rw [mem_singleton_iff] at hwy
    exact hwy ▸ hwU

private lemma closure_singleton_b (b : FiniteCircle) (hb : b = .b₀ ∨ b = .b₁) :
    closure ({b} : Set FiniteCircle) = {FiniteCircle.a₀, FiniteCircle.a₁, b} := by
  ext x
  rw [← fcLe_iff_mem_closure]
  rcases hb with rfl | rfl <;> cases x <;> simp [fcLe]

private lemma finiteCircle_continuous_mono (φ : C(FiniteCircle, FiniteCircle))
    {x y : FiniteCircle} (hxy : fcLe x y) : fcLe (φ x) (φ y) := by
  rw [fcLe_iff_mem_closure] at hxy ⊢
  have hmem := image_closure_subset_closure_image φ.continuous (mem_image_of_mem φ hxy)
  simpa [Set.image_singleton] using hmem

private lemma joined_of_fcLe {x y : FiniteCircle} (hxy : fcLe x y) : Joined x y := by
  refine ⟨{
    toFun := fun t ↦ if (t : ℝ) = 0 then x else y
    continuous_toFun := ?_
    source' := by simp
    target' := by simp }⟩
  rw [continuous_def]
  intro U hU
  by_cases hx : x ∈ U
  · have hy : y ∈ U := finiteCircle_isOpen_iff.mp hU x hx y hxy
    have hpre : (fun t : I ↦ if (t : ℝ) = 0 then x else y) ⁻¹' U = univ := by
      ext t
      simp only [mem_preimage]
      split_ifs <;> simp [hx, hy]
    rw [hpre]
    exact isOpen_univ
  · by_cases hy : y ∈ U
    · have hpre : (fun t : I ↦ if (t : ℝ) = 0 then x else y) ⁻¹' U =
          {t : I | (t : ℝ) ≠ 0} := by
        ext t
        simp only [mem_preimage, mem_ofPred_eq]
        split_ifs with ht <;> simp [hx, hy, ht]
      rw [hpre]
      exact (isOpen_ne (x := (0 : ℝ))).preimage continuous_subtype_val
    · have hpre : (fun t : I ↦ if (t : ℝ) = 0 then x else y) ⁻¹' U = ∅ := by
        ext t
        simp only [mem_preimage]
        split_ifs <;> simp [hx, hy]
      rw [hpre]
      exact isOpen_empty

private instance : PathConnectedSpace FiniteCircle := by
  refine ⟨⟨FiniteCircle.a₀⟩, fun x y ↦ ?_⟩
  have hjoin_a₀ : ∀ z : FiniteCircle, Joined z .a₀ := fun z ↦ by
    cases z
    · exact Joined.refl FiniteCircle.a₀
    · exact (joined_of_fcLe (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)).trans
        (joined_of_fcLe (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)).symm
    · exact (joined_of_fcLe (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)).symm
    · exact (joined_of_fcLe (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)).symm
  exact (hjoin_a₀ x).trans (hjoin_a₀ y).symm

private lemma nullhomotopic_fcCone (a : FiniteCircle) (ha : a = .a₀ ∨ a = .a₁) :
    (subtypeVal ({a, FiniteCircle.b₀, FiniteCircle.b₁} : Set FiniteCircle)).Nullhomotopic := by
  let U : Set FiniteCircle := {a, FiniteCircle.b₀, FiniteCircle.b₁}
  refine ⟨a, ⟨{
    toFun := fun p ↦ if (p.1 : ℝ) < 1 then p.2.1 else a
    continuous_toFun := ?_
    map_zero_left := fun u ↦ by simp
    map_one_left := fun u ↦ by simp }⟩⟩
  rw [continuous_def]
  intro V hV
  by_cases haV : a ∈ V
  · have hb₀V : FiniteCircle.b₀ ∈ V :=
      finiteCircle_isOpen_iff.mp hV a haV .b₀ (Or.inr ⟨ha, Or.inl rfl⟩)
    have hb₁V : FiniteCircle.b₁ ∈ V :=
      finiteCircle_isOpen_iff.mp hV a haV .b₁ (Or.inr ⟨ha, Or.inr rfl⟩)
    have hsub : ∀ u : U, u.1 ∈ V := fun u ↦ by
      rcases u.2 with h | h | h
      · exact h ▸ haV
      · exact h ▸ hb₀V
      · exact h ▸ hb₁V
    have hpre : (fun p : I × U ↦ if (p.1 : ℝ) < 1 then p.2.1 else a) ⁻¹' V = univ := by
      ext p
      simp only [mem_preimage, mem_univ, iff_true]
      split_ifs
      · exact hsub p.2
      · exact haV
    rw [hpre]
    exact isOpen_univ
  · have hpre : (fun p : I × U ↦ if (p.1 : ℝ) < 1 then p.2.1 else a) ⁻¹' V =
        {t : I | (t : ℝ) < 1} ×ˢ (Subtype.val ⁻¹' V) := by
      ext p
      simp only [mem_preimage, mem_prod, mem_ofPred_eq]
      split_ifs with ht
      · simp [ht]
      · simp [ht, haV]
    rw [hpre]
    exact (isOpen_Iio.preimage continuous_subtype_val).prod (hV.preimage continuous_subtype_val)

private lemma normalizedLSCategory_finiteCircle_le_one :
    TauCeti.normalizedLSCategory FiniteCircle ≤ 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, TauCeti.normalizedLSCategory_le_natCast_iff]
  let U₀ : Opens FiniteCircle :=
    ⟨{FiniteCircle.a₀, FiniteCircle.b₀, FiniteCircle.b₁}, isOpen_fcCone .a₀⟩
  let U₁ : Opens FiniteCircle :=
    ⟨{FiniteCircle.a₁, FiniteCircle.b₀, FiniteCircle.b₁}, isOpen_fcCone .a₁⟩
  refine ⟨{
    opens := ![U₀, U₁]
    subset_iUnion := fun x _ ↦ by
      rw [mem_iUnion]
      cases x
      · exact ⟨0, mem_insert _ _⟩
      · exact ⟨1, mem_insert _ _⟩
      · exact ⟨0, mem_insert_of_mem _ (mem_insert _ _)⟩
      · exact ⟨0, mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))⟩
    nullhomotopic := fun i ↦ by
      fin_cases i
      · exact nullhomotopic_fcCone .a₀ (Or.inl rfl)
      · exact nullhomotopic_fcCone .a₁ (Or.inr rfl) }⟩

private lemma not_nullhomotopic_id_finiteCircle :
    ¬ (ContinuousMap.id FiniteCircle).Nullhomotopic := by
  rintro ⟨c, ⟨H⟩⟩
  let S : Set I := {t : I | ∀ x : FiniteCircle, H (t, x) = x}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro t₀ ht₀
    have hcont : ∀ x : FiniteCircle, Continuous (fun t : I ↦ H (t, x)) := fun x ↦
      H.continuous.comp (continuous_id.prodMk continuous_const)
    let N₀ : Set I := (fun t ↦ H (t, .b₀)) ⁻¹' {.b₀}
    let N₁ : Set I := (fun t ↦ H (t, .b₁)) ⁻¹' {.b₁}
    let M₀ : Set I := (fun t ↦ H (t, .a₀)) ⁻¹' {.a₀, .b₀, .b₁}
    let M₁ : Set I := (fun t ↦ H (t, .a₁)) ⁻¹' {.a₁, .b₀, .b₁}
    refine ⟨N₀ ∩ N₁ ∩ M₀ ∩ M₁, fun t ⟨⟨⟨hn₀, hn₁⟩, hm₀⟩, hm₁⟩ x ↦ ?_, ?_, ?_⟩
    · have hb₀ : H (t, .b₀) = .b₀ := hn₀
      have hb₁ : H (t, .b₁) = .b₁ := hn₁
      let φ : C(FiniteCircle, FiniteCircle) :=
        ⟨fun y ↦ H (t, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      have hle_a₀_b₀ : fcLe (H (t, .a₀)) .b₀ :=
        hb₀ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
      have hle_a₀_b₁ : fcLe (H (t, .a₀)) .b₁ :=
        hb₁ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
      have hle_a₁_b₀ : fcLe (H (t, .a₁)) .b₀ :=
        hb₀ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
      have hle_a₁_b₁ : fcLe (H (t, .a₁)) .b₁ :=
        hb₁ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
      have ha₀ : H (t, .a₀) = .a₀ := by
        rcases (show H (t, .a₀) ∈ ({.a₀, .b₀, .b₁} : Set FiniteCircle) from hm₀) with
          h | h | h
        · exact h
        · rw [h] at hle_a₀_b₁; simp [fcLe] at hle_a₀_b₁
        · rw [h] at hle_a₀_b₀; simp [fcLe] at hle_a₀_b₀
      have ha₁ : H (t, .a₁) = .a₁ := by
        rcases (show H (t, .a₁) ∈ ({.a₁, .b₀, .b₁} : Set FiniteCircle) from hm₁) with
          h | h | h
        · exact h
        · rw [h] at hle_a₁_b₁; simp [fcLe] at hle_a₁_b₁
        · rw [h] at hle_a₁_b₀; simp [fcLe] at hle_a₁_b₀
      cases x
      · exact ha₀
      · exact ha₁
      · exact hb₀
      · exact hb₁
    · exact (((isOpen_singleton_b .b₀ (Or.inl rfl) |>.preimage (hcont .b₀)).inter
        (isOpen_singleton_b .b₁ (Or.inr rfl) |>.preimage (hcont .b₁))).inter
        ((isOpen_fcCone .a₀).preimage (hcont .a₀))).inter
        ((isOpen_fcCone .a₁).preimage (hcont .a₁))
    · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · change H (t₀, .b₀) = .b₀; exact ht₀ .b₀
      · change H (t₀, .b₁) = .b₁; exact ht₀ .b₁
      · change H (t₀, .a₀) ∈ ({.a₀, .b₀, .b₁} : Set FiniteCircle)
        rw [ht₀ .a₀]; exact mem_insert _ _
      · change H (t₀, .a₁) ∈ ({.a₁, .b₀, .b₁} : Set FiniteCircle)
        rw [ht₀ .a₁]; exact mem_insert _ _
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro t₀ ht₀ x
    have hcont : ∀ y : FiniteCircle, Continuous (fun t : I ↦ H (t, y)) := fun y ↦
      H.continuous.comp (continuous_id.prodMk continuous_const)
    have ha₀ : H (t₀, .a₀) = .a₀ := by
      have hsub : S ⊆ (fun t : I ↦ H (t, .a₀)) ⁻¹' {.a₀} := fun t ht ↦ ht .a₀
      have hcl :=
        ((isClosed_singleton_a .a₀ (Or.inl rfl)).preimage (hcont .a₀)).closure_subset_iff.mpr hsub
      exact hcl ht₀
    have ha₁ : H (t₀, .a₁) = .a₁ := by
      have hsub : S ⊆ (fun t : I ↦ H (t, .a₁)) ⁻¹' {.a₁} := fun t ht ↦ ht .a₁
      have hcl :=
        ((isClosed_singleton_a .a₁ (Or.inr rfl)).preimage (hcont .a₁)).closure_subset_iff.mpr hsub
      exact hcl ht₀
    have hb₀_mem : H (t₀, .b₀) ∈ ({.a₀, .a₁, .b₀} : Set FiniteCircle) := by
      have hsub : S ⊆ (fun t : I ↦ H (t, .b₀)) ⁻¹' closure {.b₀} := fun t ht ↦ by
        rw [mem_preimage, ht .b₀]
        exact subset_closure rfl
      have hcl := (isClosed_closure.preimage (hcont .b₀)).closure_subset_iff.mpr hsub
      rw [← closure_singleton_b .b₀ (Or.inl rfl)]
      exact hcl ht₀
    have hb₁_mem : H (t₀, .b₁) ∈ ({.a₀, .a₁, .b₁} : Set FiniteCircle) := by
      have hsub : S ⊆ (fun t : I ↦ H (t, .b₁)) ⁻¹' closure {.b₁} := fun t ht ↦ by
        rw [mem_preimage, ht .b₁]
        exact subset_closure rfl
      have hcl := (isClosed_closure.preimage (hcont .b₁)).closure_subset_iff.mpr hsub
      rw [← closure_singleton_b .b₁ (Or.inr rfl)]
      exact hcl ht₀
    let φ : C(FiniteCircle, FiniteCircle) :=
      ⟨fun y ↦ H (t₀, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hle_a₀_b₀ : fcLe .a₀ (H (t₀, .b₀)) :=
      ha₀ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)
    have hle_a₁_b₀ : fcLe .a₁ (H (t₀, .b₀)) :=
      ha₁ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)
    have hle_a₀_b₁ : fcLe .a₀ (H (t₀, .b₁)) :=
      ha₀ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
    have hle_a₁_b₁ : fcLe .a₁ (H (t₀, .b₁)) :=
      ha₁ ▸ finiteCircle_continuous_mono φ (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
    have hb₀ : H (t₀, .b₀) = .b₀ := by
      rcases hb₀_mem with h | h | h
      · rw [h] at hle_a₁_b₀; simp [fcLe] at hle_a₁_b₀
      · rw [h] at hle_a₀_b₀; simp [fcLe] at hle_a₀_b₀
      · exact h
    have hb₁ : H (t₀, .b₁) = .b₁ := by
      rcases hb₁_mem with h | h | h
      · rw [h] at hle_a₁_b₁; simp [fcLe] at hle_a₁_b₁
      · rw [h] at hle_a₀_b₁; simp [fcLe] at hle_a₀_b₁
      · exact h
    cases x
    · exact ha₀
    · exact ha₁
    · exact hb₀
    · exact hb₁
  have hS_univ : S = univ :=
    (isClopen_iff.mp ⟨hS_closed, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨0, fun x ↦ H.apply_zero x⟩)
  have h1 : (1 : I) ∈ S := hS_univ.symm ▸ mem_univ (1 : I)
  have h01 : FiniteCircle.a₀ = .a₁ := by
    have hca₀ : H (1, .a₀) = .a₀ := h1 .a₀
    have hca₁ : H (1, .a₁) = .a₁ := h1 .a₁
    rw [H.apply_one .a₀] at hca₀
    rw [H.apply_one .a₁] at hca₁
    exact hca₀.symm.trans hca₁
  cases h01

private lemma normalizedLSCategory_finiteCircle_eq_one :
    TauCeti.normalizedLSCategory FiniteCircle = 1 := by
  refine le_antisymm normalizedLSCategory_finiteCircle_le_one ?_
  by_contra! hlt
  have h0 : TauCeti.normalizedLSCategory FiniteCircle = 0 := by
    cases hcat : TauCeti.normalizedLSCategory FiniteCircle with
    | top => simp [hcat] at hlt
    | coe k =>
      rw [hcat] at hlt
      have hk : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hlt)
      simp [hk]
  rw [TauCeti.normalizedLSCategory_eq_zero_iff] at h0
  exact not_nullhomotopic_id_finiteCircle ((contractible_iff_id_nullhomotopic FiniteCircle).mp h0)

private def finiteCircleFlipFun : FiniteCircle → FiniteCircle
  | .a₀ => .a₁
  | .a₁ => .a₀
  | .b₀ => .b₀
  | .b₁ => .b₁

private def finiteCircleFlip : C(FiniteCircle, FiniteCircle) where
  toFun := finiteCircleFlipFun
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [finiteCircle_isOpen_iff]
    intro x hx y hxy
    apply finiteCircle_isOpen_iff.mp hU _ hx
    cases x <;> cases y <;> simp_all [fcLe, finiteCircleFlipFun]

private lemma finiteCircle_prod_isOpen_upward {U : Set (FiniteCircle × FiniteCircle)}
    (hU : IsOpen U) {x₁ x₂ y₁ y₂ : FiniteCircle}
    (hx : (x₁, x₂) ∈ U) (h₁ : fcLe x₁ y₁) (h₂ : fcLe x₂ y₂) : (y₁, y₂) ∈ U := by
  rcases isOpen_prod_iff.mp hU x₁ x₂ hx with ⟨V₁, V₂, hV₁, hV₂, hx₁, hx₂, hsub⟩
  exact hsub ⟨finiteCircle_isOpen_iff.mp hV₁ x₁ hx₁ y₁ h₁,
    finiteCircle_isOpen_iff.mp hV₂ x₂ hx₂ y₂ h₂⟩

private lemma false_of_nullhomotopic_retract
    {U : Opens (FiniteCircle × FiniteCircle)}
    (hU : (subtypeVal (U : Set (FiniteCircle × FiniteCircle))).Nullhomotopic)
    (ι : C(FiniteCircle, FiniteCircle × FiniteCircle))
    (r : C(FiniteCircle × FiniteCircle, FiniteCircle))
    (hmem : ∀ x, ι x ∈ (U : Set (FiniteCircle × FiniteCircle)))
    (hri : r.comp ι = ContinuousMap.id FiniteCircle) : False := by
  let ιU : C(FiniteCircle, U) := ⟨fun x ↦ ⟨ι x, hmem x⟩, ι.continuous.subtype_mk hmem⟩
  have hnull :
      (r.comp ((subtypeVal (U : Set (FiniteCircle × FiniteCircle))).comp ιU)).Nullhomotopic :=
    (hU.comp_left ιU).comp_right r
  have hid : r.comp ((subtypeVal (U : Set (FiniteCircle × FiniteCircle))).comp ιU) =
      ContinuousMap.id FiniteCircle := by
    ext x
    exact ContinuousMap.congr_fun hri x
  rw [hid] at hnull
  exact not_nullhomotopic_id_finiteCircle hnull

private lemma false_of_nullhomotopic_retract_corners
    {U : Opens (FiniteCircle × FiniteCircle)}
    (hU : (subtypeVal (U : Set (FiniteCircle × FiniteCircle))).Nullhomotopic)
    {p : FiniteCircle × FiniteCircle} (hpU : p ∈ U)
    (ι : C(FiniteCircle, FiniteCircle × FiniteCircle))
    (r : C(FiniteCircle × FiniteCircle, FiniteCircle))
    (hri : r.comp ι = ContinuousMap.id FiniteCircle)
    (ha₀ : ι .a₀ ∈ U) (ha₁ : ι .a₁ ∈ U)
    (hb₀ : fcLe p.1 (ι .b₀).1 ∧ fcLe p.2 (ι .b₀).2)
    (hb₁ : fcLe p.1 (ι .b₁).1 ∧ fcLe p.2 (ι .b₁).2) : False := by
  refine false_of_nullhomotopic_retract hU ι r (fun x ↦ ?_) hri
  cases x
  · exact ha₀
  · exact ha₁
  · exact finiteCircle_prod_isOpen_upward U.isOpen hpU hb₀.1 hb₀.2
  · exact finiteCircle_prod_isOpen_upward U.isOpen hpU hb₁.1 hb₁.2

private lemma false_of_nullhomotopic_pair
    {U : Opens (FiniteCircle × FiniteCircle)}
    (hU : (subtypeVal (U : Set (FiniteCircle × FiniteCircle))).Nullhomotopic)
    {p q : FiniteCircle × FiniteCircle}
    (hpU : p ∈ U) (hqU : q ∈ U) (hpq : p ≠ q)
    (hp : (p.1 = .a₀ ∨ p.1 = .a₁) ∧ (p.2 = .a₀ ∨ p.2 = .a₁))
    (hq : (q.1 = .a₀ ∨ q.1 = .a₁) ∧ (q.2 = .a₀ ∨ q.2 = .a₁)) : False := by
  by_cases hp1 : p.1 = q.1
  · have hp2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext hp1 h)
    refine false_of_nullhomotopic_retract_corners hU hpU
      ⟨fun x ↦ (p.1, x), continuous_const.prodMk continuous_id⟩ ContinuousMap.snd
      (ContinuousMap.ext fun _ ↦ rfl) ?_ ?_
      ⟨fcLe_refl p.1, Or.inr ⟨hp.2, Or.inl rfl⟩⟩ ⟨fcLe_refl p.1, Or.inr ⟨hp.2, Or.inr rfl⟩⟩
    · rcases hp.2 with h | h
      · change (p.1, FiniteCircle.a₀) ∈ (U : Set _); rw [← h]; exact hpU
      · rcases hq.2 with hq2 | hq2
        · change (p.1, FiniteCircle.a₀) ∈ (U : Set _); rw [hp1, ← hq2]; exact hqU
        · exact False.elim (hp2 (h.trans hq2.symm))
    · rcases hp.2 with h | h
      · rcases hq.2 with hq2 | hq2
        · exact False.elim (hp2 (h.trans hq2.symm))
        · change (p.1, FiniteCircle.a₁) ∈ (U : Set _); rw [hp1, ← hq2]; exact hqU
      · change (p.1, FiniteCircle.a₁) ∈ (U : Set _); rw [← h]; exact hpU
  · by_cases hp2 : p.2 = q.2
    · refine false_of_nullhomotopic_retract_corners hU hpU
        ⟨fun x ↦ (x, p.2), continuous_id.prodMk continuous_const⟩ ContinuousMap.fst
        (ContinuousMap.ext fun _ ↦ rfl) ?_ ?_
        ⟨Or.inr ⟨hp.1, Or.inl rfl⟩, fcLe_refl p.2⟩ ⟨Or.inr ⟨hp.1, Or.inr rfl⟩, fcLe_refl p.2⟩
      · rcases hp.1 with h | h
        · change (FiniteCircle.a₀, p.2) ∈ (U : Set _); rw [← h]; exact hpU
        · rcases hq.1 with hq1 | hq1
          · change (FiniteCircle.a₀, p.2) ∈ (U : Set _); rw [hp2, ← hq1]; exact hqU
          · exact False.elim (hp1 (h.trans hq1.symm))
      · rcases hp.1 with h | h
        · rcases hq.1 with hq1 | hq1
          · exact False.elim (hp1 (h.trans hq1.symm))
          · change (FiniteCircle.a₁, p.2) ∈ (U : Set _); rw [hp2, ← hq1]; exact hqU
        · change (FiniteCircle.a₁, p.2) ∈ (U : Set _); rw [← h]; exact hpU
    · by_cases hdiag : p.1 = p.2
      · have hqdiag : q.1 = q.2 := by
          rcases hp.1 with hp1a | hp1a <;> rcases hq.1 with hq1a | hq1a <;>
            rcases hq.2 with hq2a | hq2a <;> simp_all
        have hp_eq : (p.1, p.1) = p := Prod.ext rfl hdiag
        have hq_eq : (q.1, q.1) = q := Prod.ext rfl hqdiag
        refine false_of_nullhomotopic_retract_corners hU hpU
          ⟨fun x ↦ (x, x), continuous_id.prodMk continuous_id⟩ ContinuousMap.fst
          (ContinuousMap.ext fun _ ↦ rfl) ?_ ?_
          ⟨Or.inr ⟨hp.1, Or.inl rfl⟩, Or.inr ⟨hp.2, Or.inl rfl⟩⟩
          ⟨Or.inr ⟨hp.1, Or.inr rfl⟩, Or.inr ⟨hp.2, Or.inr rfl⟩⟩
        · rcases hp.1 with h | h
          · change (FiniteCircle.a₀, FiniteCircle.a₀) ∈ (U : Set _)
            rw [← h, hp_eq]; exact hpU
          · rcases hq.1 with hq1 | hq1
            · change (FiniteCircle.a₀, FiniteCircle.a₀) ∈ (U : Set _)
              rw [← hq1, hq_eq]; exact hqU
            · exact False.elim (hp1 (h.trans hq1.symm))
        · rcases hp.1 with h | h
          · rcases hq.1 with hq1 | hq1
            · exact False.elim (hp1 (h.trans hq1.symm))
            · change (FiniteCircle.a₁, FiniteCircle.a₁) ∈ (U : Set _)
              rw [← hq1, hq_eq]; exact hqU
          · change (FiniteCircle.a₁, FiniteCircle.a₁) ∈ (U : Set _)
            rw [← h, hp_eq]; exact hpU
      · have hpflip : p.2 = finiteCircleFlip p.1 := by
          rcases hp.1 with h | h <;> rcases hp.2 with h2 | h2 <;>
            simp_all [finiteCircleFlip, finiteCircleFlipFun]
        have hqflip : q.2 = finiteCircleFlip q.1 := by
          rcases hp.1 with hp1a | hp1a <;> rcases hp.2 with hp2a | hp2a <;>
            rcases hq.1 with hq1a | hq1a <;> rcases hq.2 with hq2a | hq2a <;>
            simp_all [finiteCircleFlip, finiteCircleFlipFun]
        have hp_eq : (p.1, finiteCircleFlip p.1) = p := Prod.ext rfl hpflip.symm
        have hq_eq : (q.1, finiteCircleFlip q.1) = q := Prod.ext rfl hqflip.symm
        refine false_of_nullhomotopic_retract_corners hU hpU
          ⟨fun x ↦ (x, finiteCircleFlip x), continuous_id.prodMk finiteCircleFlip.continuous⟩
          ContinuousMap.fst (ContinuousMap.ext fun _ ↦ rfl) ?_ ?_
          ⟨Or.inr ⟨hp.1, Or.inl rfl⟩, Or.inr ⟨hp.2, Or.inl rfl⟩⟩
          ⟨Or.inr ⟨hp.1, Or.inr rfl⟩, Or.inr ⟨hp.2, Or.inr rfl⟩⟩
        · rcases hp.1 with h | h
          · change (FiniteCircle.a₀, finiteCircleFlip .a₀) ∈ (U : Set _)
            rw [← h, hp_eq]; exact hpU
          · rcases hq.1 with hq1 | hq1
            · change (FiniteCircle.a₀, finiteCircleFlip .a₀) ∈ (U : Set _)
              rw [← hq1, hq_eq]; exact hqU
            · exact False.elim (hp1 (h.trans hq1.symm))
        · rcases hp.1 with h | h
          · rcases hq.1 with hq1 | hq1
            · exact False.elim (hp1 (h.trans hq1.symm))
            · change (FiniteCircle.a₁, finiteCircleFlip .a₁) ∈ (U : Set _)
              rw [← hq1, hq_eq]; exact hqU
          · change (FiniteCircle.a₁, finiteCircleFlip .a₁) ∈ (U : Set _)
            rw [← h, hp_eq]; exact hpU

private lemma three_le_normalizedLSCategory_finiteCircle_prod :
    (3 : ℕ∞) ≤ TauCeti.normalizedLSCategory (FiniteCircle × FiniteCircle) := by
  by_contra! hlt
  have hk_lt :
      ∃ k : ℕ, k < 3 ∧ TauCeti.normalizedLSCategory (FiniteCircle × FiniteCircle) = k := by
    cases hcat : TauCeti.normalizedLSCategory (FiniteCircle × FiniteCircle) with
    | top => simp [hcat] at hlt
    | coe k =>
      rw [hcat] at hlt
      exact ⟨k, Nat.cast_lt.mp hlt, rfl⟩
  obtain ⟨k, hk3, hcat⟩ := hk_lt
  obtain ⟨c⟩ := TauCeti.nonempty_lsCategoricalCover_of_normalizedLSCategory_eq hcat
  let m : Fin 4 → FiniteCircle × FiniteCircle :=
    ![(.a₀, .a₀), (.a₀, .a₁), (.a₁, .a₀), (.a₁, .a₁)]
  have hm_mem : ∀ j : Fin 4, ∃ i : Fin (k + 1), m j ∈ c.opens i := fun j ↦
    mem_iUnion.mp (c.subset_iUnion (mem_univ (m j)))
  choose idx hidx using hm_mem
  have hcard : Fintype.card (Fin (k + 1)) < Fintype.card (Fin 4) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨j, k', hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx hcard
  have hm_ne : m j ≠ m k' := by
    fin_cases j <;> fin_cases k' <;> simp_all [m]
  have hm_corner : ∀ t : Fin 4,
      ((m t).1 = .a₀ ∨ (m t).1 = .a₁) ∧ ((m t).2 = .a₀ ∨ (m t).2 = .a₁) := fun t ↦ by
    fin_cases t <;> simp [m]
  exact false_of_nullhomotopic_pair (c.nullhomotopic (idx j)) (hidx j)
    (heq ▸ hidx k') hm_ne (hm_corner j) (hm_corner k')

/-- **Counterexample to unguarded Proposition 3.4 (Proposition 4, `arxiv.tex:327–329`)**:
codomain normality (`NormalSpace Y` and `NormalSpace W`) does not imply
`TC^P(f × g, B × D) ≤ TC^P(f, B) + TC^P(g, D)` even when `f, g` are Hurewicz fibrations
between path-connected spaces (`X = Z = K(S¹)` the 4-point finite topological circle and
`Y = W = PUnit`, `f = g = const`, `B = D = {a₀}` give `1 + 1 < 3 ≤ TC^P(f × g, B × D)`). -/
theorem exists_codomainNormal_pavesicTargetedTC_prodMap_gt.{w} :
    ∃ (X Y Z W : Type)
      (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
      (_ : TopologicalSpace Z) (_ : TopologicalSpace W)
      (f : C(X, Y)) (g : C(Z, W)) (B : Set X) (D : Set Z),
      PathConnectedSpace X ∧ PathConnectedSpace Y ∧
      PathConnectedSpace Z ∧ PathConnectedSpace W ∧
      NormalSpace Y ∧ NormalSpace W ∧
      TauCeti.IsHurewiczFibration.{w} f ∧
      TauCeti.IsHurewiczFibration.{w} g ∧
      B.Nonempty ∧ D.Nonempty ∧
      pavesicTargetedTC f B + pavesicTargetedTC g D <
        pavesicTargetedTC (f.prodMap g) (B ×ˢ D) := by
  let f : C(FiniteCircle, PUnit.{1}) := ContinuousMap.const FiniteCircle PUnit.unit
  refine ⟨FiniteCircle, PUnit.{1}, FiniteCircle, PUnit.{1},
    inferInstance, inferInstance, inferInstance, inferInstance,
    f, f, {FiniteCircle.a₀}, {FiniteCircle.a₀},
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    TauCeti.isHurewiczFibration_of_subsingleton.{w},
    TauCeti.isHurewiczFibration_of_subsingleton.{w},
    singleton_nonempty _, singleton_nonempty _, ?_⟩
  rw [pavesicTargetedTC_singleton_eq_normalizedLSCategory,
    normalizedLSCategory_finiteCircle_eq_one,
    Set.singleton_prod_singleton,
    pavesicTargetedTC_singleton_eq_normalizedLSCategory]
  exact lt_of_lt_of_le (by norm_num : (1 : ℕ∞) + 1 < 3)
    three_le_normalizedLSCategory_finiteCircle_prod

end SourceErrataCounterexamples

end Papers.arxiv_2209_06494
