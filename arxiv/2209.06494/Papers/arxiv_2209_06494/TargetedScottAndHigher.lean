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

public import Papers.arxiv_2209_06494.TargetedPavesic

/-!
# Scott's Targeted Complexity and Higher Targeted Complexity of a Map

This module formalizes Sections 5 and 6 of Aghili, Mirebrahimi, and Babaee (`arXiv:2209.06494v1`):

- **Section 5 (`TC^S(f, B)`)**: Scott's targeted topological complexity `scottTargetedTC`
  (Definition 5.1), its comparison `TC^S(f, B) ≤ TC^S(f)` (Proposition 5.2), unconditional
  homotopy invariance `f ≃ g → TC^S(f, B) = TC^S(g, B)` (Proposition 5.3), comparison with
  Pavešić's targeted complexity `TC^S(f, B) ≤ TC^P(f, B)` (Proposition 5.4), domain and codomain
  relative complexity bounds `TC^S(f, B) ≤ min {TC(X, B), TC(Y, f(B))}` (Proposition 5.5),
  binary and `n`-fold composition inequalities (Proposition 5.6 and
  n-fold composition display (line 588)), and the subadditive product inequality
  `TC^S(f × g, B × D) ≤ TC^S(f, B) + TC^S(g, D)` (Proposition 5.7).
- **Section 6 (`TC_n(f)` and `TC_n(f, B)`)**: Higher topological complexity of a map
  `higherMapTC n f := D(f p_1, …, f p_n)` (Definition 6.1 and Remark 6.2), higher targeted
  complexity `higherTargetedMapTC n f B := D(\bar{f} \pi_1, …, \bar{f} \pi_n)` (Definition 6.3,
  ), homotopy invariance, left composition `TC_n(g \circ f, B) ≤ TC_n(f, B)`
  (Proposition 6.4), product inequality `TC_n(f × g, B × D) ≤ TC_n(f, B) + TC_n(g, D)`
  (Proposition 6.5), index monotonicity `TC_n(f, B) ≤ TC_{n+1}(f, B)` (Proposition 6.6), and
  boundary repairs for `B = ∅` and proper `B`.

## Main declarations

- `Papers.arxiv_2209_06494.TargetedScottMotionPlannerOn`,
  `Papers.arxiv_2209_06494.scottTargetedTC`,
  `Papers.arxiv_2209_06494.scottTargetedTC_eq_homotopicDistance₂`: Definition 5.1 and
  homotopic-distance characterization.
- `Papers.arxiv_2209_06494.scottTargetedTC_le_scottMapTC`,
  `Papers.arxiv_2209_06494.scottTargetedTC_congr_homotopic`,
  `Papers.arxiv_2209_06494.scottTargetedTC_le_pavesicTargetedTC`,
  `Papers.arxiv_2209_06494.scottTargetedTC_le_strictPavesicTargetedTC`,
  `Papers.arxiv_2209_06494.scottTargetedTC_le_min_shortRelativeTC`,
  `Papers.arxiv_2209_06494.scottTargetedTC_comp_le`,
  `Papers.arxiv_2209_06494.scottTargetedTC_compChain_le`,
  `Papers.arxiv_2209_06494.scottTargetedTC_prodMap_le`: Propositions 5.2–5.7 and `n`-fold
  composition.
- `Papers.arxiv_2209_06494.higherMapTC`,
  `Papers.arxiv_2209_06494.higherMapTC_id_eq`,
  `Papers.arxiv_2209_06494.higherMapTC_two_eq_scottMapTC`,
  `Papers.arxiv_2209_06494.higherTargetedMapTC`,
  `Papers.arxiv_2209_06494.higherTargetedMapTC_congr_homotopic_pair`,
  `Papers.arxiv_2209_06494.higherTargetedMapTC_comp_le`,
  `Papers.arxiv_2209_06494.higherTargetedMapTC_prodMap_le`,
  `Papers.arxiv_2209_06494.higherTargetedMapTC_le_succ`: Definitions 6.1, 6.3 and
  Propositions 6.4–6.6.
-/

public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

namespace Papers.arxiv_2209_06494

private def homeomorphToContinuousMap {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : C(α, β) :=
  ⟨e, e.continuous⟩

/-! ### 1. Section 5: Scott's Complexity with Target `TC^S(f, B)` -/

section TargetedScott

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- A targeted Scott `f`-motion planner on `U ⊆ X × B`: a continuous map `\sigma : U → Y^I`
such that `\sigma(x, b)(0) = f(x)` and `\sigma(x, b)(1) = f(b)`
(Aghili--Mirebrahimi--Babaee, Section 5, Definition 5.1). -/
@[expose] def TargetedScottMotionPlannerOn (f : C(X, Y)) (B : Set X) (U : Set (X × B)) : Prop :=
  ∃ planner : C(U, C(I, Y)), ∀ q : U, planner q 0 = f q.1.1 ∧ planner q 1 = f q.1.2.1

/-- Equivalence between targeted Scott motion planners and local homotopies on `U ⊆ X × B`. -/
theorem targetedScottMotionPlannerOn_iff_homotopic (f : C(X, Y)) (B : Set X) (U : Set (X × B)) :
    TargetedScottMotionPlannerOn f B U ↔
      (f.comp (ContinuousMap.fst.comp (subtypeVal U))).Homotopic
        (f.comp ((subtypeVal B).comp (ContinuousMap.snd.comp (subtypeVal U)))) := by
  refine ⟨fun ⟨planner, hplanner⟩ ↦ ?_, fun ⟨H⟩ ↦ ?_⟩
  · refine ⟨{
      toFun := fun p ↦ planner p.2 p.1
      continuous_toFun := continuous_eval.comp ((planner.continuous.comp continuous_snd).prodMk
        continuous_fst)
      map_zero_left := fun q ↦ (hplanner q).1
      map_one_left := fun q ↦ (hplanner q).2 }⟩
  · let Hswap : C(U × I, Y) :=
      H.toContinuousMap.comp ⟨fun p : U × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
    exact ⟨Hswap.curry, fun q ↦ ⟨H.apply_zero q, H.apply_one q⟩⟩

/-- An open cover of `X × B` of size `n` admitting targeted Scott `f`-motion planners. -/
structure TargetedScottCover (f : C(X, Y)) (B : Set X) (n : ℕ) where
  /-- Open sets covering `X × B`. -/
  opens : Fin n → Opens (X × B)
  /-- Union of the open sets is `univ`. -/
  iUnion_eq : (⋃ i, (opens i : Set (X × B))) = univ
  /-- Each open set admits a targeted Scott `f`-motion planner. -/
  hasPlanner : ∀ i, TargetedScottMotionPlannerOn f B (opens i : Set (X × B))

/-- Unnormalized count of open sets in a targeted Scott `f`-motion planning cover of `X × B`. -/
@[expose] noncomputable def scottTargetedTCCount (f : C(X, Y)) (B : Set X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (TargetedScottCover f B n)), (n : ℕ∞)

/-- **Scott's targeted complexity of a map** `TC^S(f, B)`
(Aghili--Mirebrahimi--Babaee, Section 5, Definition 5.1): the least integer `n ≥ 0` such that
`X × B` is covered by `n + 1` open subsets admitting targeted `f`-motion planners (`0` if `X × B`
is empty). -/
@[expose] noncomputable def scottTargetedTC (f : C(X, Y)) (B : Set X) : ℕ∞ :=
  scottTargetedTCCount f B - 1

/-- **Homotopic-distance characterization of `TC^S(f, B)`**:
`TC^S(f, B) = D(f \circ p_1, f \circ i_B \circ p_2)` on `X × B`. -/
theorem scottTargetedTC_eq_homotopicDistance₂ (f : C(X, Y)) (B : Set X) :
    scottTargetedTC f B =
      homotopicDistance₂
        (f.comp (ContinuousMap.fst : C(X × B, X)))
        (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B)))) := by
  rcases isEmpty_or_nonempty (X × B) with hemp | hne
  · have hc : TargetedScottCover f B 0 := {
      opens := Fin.elim0
      iUnion_eq := by ext q; exact False.elim (hemp.false q)
      hasPlanner := fun i ↦ i.elim0 }
    have h0 : scottTargetedTCCount f B = 0 :=
      nonpos_iff_eq_zero.mp (iInf_le_of_le 0
        (iInf_le (fun _ : Nonempty (TargetedScottCover f B 0) ↦ (0 : ℕ∞)) ⟨hc⟩))
    rw [scottTargetedTC, h0, homotopicDistance₂_def, homotopicDistance_of_isEmpty]
    rfl
  · have hcount : scottTargetedTCCount f B =
        homotopicDistanceCount
          (fun b : Bool ↦ cond b
            (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
            (f.comp (ContinuousMap.fst : C(X × B, X)))) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
        refine iInf_le_of_le n
          (iInf_le (fun _ : Nonempty (TargetedScottCover f B n) ↦ (n : ℕ∞)) ⟨{
            opens := c.opens
            iUnion_eq := eq_univ_of_forall fun q ↦ c.subset_iUnion (mem_univ q)
            hasPlanner := fun i ↦
              (targetedScottMotionPlannerOn_iff_homotopic f B (c.opens i : Set (X × B))).mpr
                (c.pairwise_homotopic i false true) }⟩)
      · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
        refine iInf_le_of_le n
          (iInf_le (fun _ : Nonempty (HomotopicDistanceCover _ n) ↦ (n : ℕ∞)) ⟨{
            opens := c.opens
            subset_iUnion := fun q _ ↦ c.iUnion_eq ▸ mem_univ q
            pairwise_homotopic := fun i a b ↦ ?_ }⟩)
        have h01 := (targetedScottMotionPlannerOn_iff_homotopic f B (c.opens i : Set (X × B))).mp
          (c.hasPlanner i)
        cases a <;> cases b
        · exact Homotopic.refl _
        · exact h01
        · exact h01.symm
        · exact Homotopic.refl _
    rw [scottTargetedTC, homotopicDistance₂_def, homotopicDistance_def, hcount]

/-- When `B` is empty, `X × ∅ = ∅`, so `TC^S(f, ∅) = 0`. -/
@[simp] theorem scottTargetedTC_empty (f : C(X, Y)) :
    scottTargetedTC f ∅ = 0 := by
  rw [scottTargetedTC_eq_homotopicDistance₂, homotopicDistance₂_def, homotopicDistance_of_isEmpty]

/-- When `B = univ`, `TC^S(f, X) = TC^S(f)`. -/
@[simp] theorem scottTargetedTC_univ_eq (f : C(X, Y)) :
    scottTargetedTC f univ = scottMapTC f := by
  let e : X × (univ : Set X) ≃ₜ X × X := (Homeomorph.refl X).prodCongr (Homeomorph.Set.univ X)
  let eMap : C(X × (univ : Set X), X × X) := homeomorphToContinuousMap e
  let eSymmMap : C(X × X, X × (univ : Set X)) := homeomorphToContinuousMap e.symm
  rw [scottTargetedTC_eq_homotopicDistance₂, scottMapTC_eq_homotopicDistance₂]
  refine le_antisymm ?_ ?_
  · have hcomp1 : (f.comp (ContinuousMap.fst : C(X × X, X))).comp eMap =
        f.comp (ContinuousMap.fst : C(X × (univ : Set X), X)) := rfl
    have hcomp2 : (f.comp (ContinuousMap.snd : C(X × X, X))).comp eMap =
        f.comp ((subtypeVal (univ : Set X)).comp (ContinuousMap.snd : C(X × (univ : Set X), _))) :=
      rfl
    have hdist := homotopicDistance_comp_right_le
      (fun b : Bool ↦ cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst)) eMap
    have hcongr := homotopicDistance_congr_homotopic
      (f := fun b : Bool ↦
        (cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst)).comp eMap)
      (g := fun b : Bool ↦ cond b
        (f.comp ((subtypeVal (univ : Set X)).comp (ContinuousMap.snd : C(X × (univ : Set X), _))))
        (f.comp (ContinuousMap.fst : C(X × (univ : Set X), X))))
      (fun b ↦ by cases b <;> [exact hcomp1 ▸ Homotopic.refl _; exact hcomp2 ▸ Homotopic.refl _])
    rw [homotopicDistance₂_def, ← hcongr]
    exact hdist
  · have hcomp1 :
        (f.comp (ContinuousMap.fst : C(X × (univ : Set X), X))).comp eSymmMap =
        f.comp (ContinuousMap.fst : C(X × X, X)) := rfl
    have hcomp2 :
        (f.comp ((subtypeVal (univ : Set X)).comp
          (ContinuousMap.snd : C(X × (univ : Set X), _)))).comp eSymmMap =
        f.comp (ContinuousMap.snd : C(X × X, X)) := rfl
    have hdist := homotopicDistance_comp_right_le
      (fun b : Bool ↦ cond b
        (f.comp ((subtypeVal (univ : Set X)).comp (ContinuousMap.snd : C(X × (univ : Set X), _))))
        (f.comp (ContinuousMap.fst : C(X × (univ : Set X), X)))) eSymmMap
    have hcongr := homotopicDistance_congr_homotopic
      (f := fun b : Bool ↦
        (cond b
          (f.comp ((subtypeVal (univ : Set X)).comp (ContinuousMap.snd : C(X × (univ : Set X), _))))
          (f.comp (ContinuousMap.fst : C(X × (univ : Set X), X)))).comp eSymmMap)
      (g := fun b : Bool ↦ cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst))
      (fun b ↦ by cases b <;> [exact hcomp1 ▸ Homotopic.refl _; exact hcomp2 ▸ Homotopic.refl _])
    rw [homotopicDistance₂_def, ← hcongr]
    exact hdist

end TargetedScott

/-- For the identity map `id_X`, `TC^S(id_X, B) = TC(X, B)`. -/
@[simp] theorem scottTargetedTC_id_eq (X : Type*) [TopologicalSpace X] (B : Set X) :
    scottTargetedTC (ContinuousMap.id X) B = shortRelativeTC X B := by
  rw [scottTargetedTC, scottTargetedTCCount, shortRelativeTC_def,
    TauCeti.relativeTopologicalComplexity_eq_strictSectionalCategory,
    TauCeti.strictSectionalCategory_def]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
    refine iInf_le_of_le n
      (iInf_le (fun _ : Nonempty (TargetedScottCover (ContinuousMap.id X) B n) ↦ (n : ℕ∞)) ⟨{
        opens := c.opens
        iUnion_eq := eq_univ_of_forall fun q ↦ c.subset_iUnion (mem_univ q)
        hasPlanner := fun i ↦ ?_ }⟩)
    obtain ⟨s, hs⟩ := c.hasStrictSection i
    refine ⟨⟨fun q ↦ (s q).1, continuous_subtype_val.comp s.continuous⟩, fun q ↦ ⟨?_, ?_⟩⟩
    · exact congrArg Prod.fst (ContinuousMap.congr_fun hs q)
    · exact congrArg (fun p : X × B ↦ p.2.1) (ContinuousMap.congr_fun hs q)
  · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
    refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
      { opens := c.opens
        subset_iUnion := fun q _ ↦ by
          have hq : q ∈ (univ : Set (X × B)) := mem_univ q
          rw [← c.iUnion_eq] at hq
          exact hq
        hasStrictSection := fun i ↦ ?_ }
    obtain ⟨planner, hplanner⟩ := c.hasPlanner i
    have hmem : ∀ q : c.opens i, planner q 1 ∈ B := fun q ↦
      (hplanner q).2 ▸ q.1.2.2
    let s : C(c.opens i, TauCeti.RelativePathSpace X B) :=
      ⟨fun q ↦ ⟨planner q, hmem q⟩, planner.continuous.subtype_mk hmem⟩
    refine ⟨s, ContinuousMap.ext fun q ↦ Prod.ext ?_ ?_⟩
    · exact (hplanner q).1
    · exact Subtype.ext (hplanner q).2

section TargetedScottComparisons

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- **Proposition 5.2 (Section 5, line 503)**: `TC^S(f, B) ≤ TC^S(f)` for every map `f : C(X, Y)`
and target `B : Set X`. -/
theorem scottTargetedTC_le_scottMapTC (f : C(X, Y)) (B : Set X) :
    scottTargetedTC f B ≤ scottMapTC f := by
  rw [scottTargetedTC_eq_homotopicDistance₂, scottMapTC_eq_homotopicDistance₂,
    homotopicDistance₂_def, homotopicDistance₂_def]
  let incl : C(X × B, X × X) := (ContinuousMap.id X).prodMap (subtypeVal B)
  have hfun : (fun b : Bool ↦ cond b
      (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
      (f.comp (ContinuousMap.fst : C(X × B, X)))) =
      fun b : Bool ↦ (cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst)).comp incl :=
    funext fun b ↦ by cases b <;> rfl
  rw [hfun]
  exact homotopicDistance_comp_right_le
    (fun b : Bool ↦ cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst)) incl

/-- **Proposition 5.3 (Section 5, line 518)**: `TC^S(f, B)` is an unconditional homotopy
invariant: if `f \simeq g`, then `TC^S(f, B) = TC^S(g, B)`. -/
theorem scottTargetedTC_congr_homotopic {f g : C(X, Y)} (hfg : f.Homotopic g) (B : Set X) :
    scottTargetedTC f B = scottTargetedTC g B := by
  rw [scottTargetedTC_eq_homotopicDistance₂, scottTargetedTC_eq_homotopicDistance₂]
  refine homotopicDistance_congr_homotopic fun b ↦ ?_
  cases b
  · exact hfg.comp (Homotopic.refl _)
  · exact hfg.comp (Homotopic.refl _)

/-- **Proposition 5.4 (Proposition 11, Section 5, line 538)**:
`TC^S(f, B) ≤ TC^P(f, B)` holds unconditionally for every continuous map `f : C(X, Y)` and
`B : Set X`. -/
theorem scottTargetedTC_le_pavesicTargetedTC (f : C(X, Y)) (B : Set X) :
    scottTargetedTC f B ≤ pavesicTargetedTC f B := by
  rw [scottTargetedTC, pavesicTargetedTC_def, TauCeti.sectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let mapXB : C(X × B, X × (f '' B)) :=
    ⟨fun q ↦ (q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩),
      continuous_fst.prodMk
        ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  refine iInf_le_of_le n
    (iInf_le (fun _ : Nonempty (TargetedScottCover f B n) ↦ (n : ℕ∞)) ⟨{
      opens := fun i ↦ Opens.comap mapXB (c.opens i)
      iUnion_eq := by
        refine eq_univ_of_forall fun q ↦ ?_
        obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (mapXB q)))
        exact mem_iUnion.mpr ⟨i, hi⟩
      hasPlanner := fun i ↦ ?_ }⟩)
  obtain ⟨s, ⟨H⟩⟩ := c.hasHomotopySection i
  let V := Opens.comap mapXB (c.opens i)
  let mapV : C(V, c.opens i) := ⟨fun v ↦ ⟨mapXB v.1, v.2⟩, by fun_prop⟩
  let α₁ : C(V, C(I, Y)) := ContinuousMap.curry
    ⟨fun p : V × I ↦ f ((H (unitInterval.symm p.2, mapV p.1)).1),
      f.continuous.comp (continuous_fst.comp (H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          (mapV.continuous.comp continuous_fst))))⟩
  let α₂ : C(V, C(I, Y)) :=
    ⟨fun v ↦ f.comp (s (mapV v)).1,
      (continuous_postcomp f).comp (continuous_subtype_val.comp (s.comp mapV).continuous)⟩
  let α₃ : C(V, C(I, Y)) := ContinuousMap.curry
    ⟨fun p : V × I ↦ (H (p.2, mapV p.1)).2.1,
      continuous_subtype_val.comp (continuous_snd.comp (H.continuous.comp
        (continuous_snd.prodMk (mapV.continuous.comp continuous_fst))))⟩
  have h12 : ∀ v : V, α₁ v 1 = α₂ v 0 := fun v ↦ by
    change f ((H (unitInterval.symm 1, mapV v)).1) = f ((s (mapV v)).1 0)
    rw [unitInterval.symm_one]
    exact congrArg (fun p : X × (f '' B) ↦ f p.1) (H.apply_zero (mapV v))
  let α₁₂ : C(V, C(I, Y)) :=
    ⟨fun v ↦ concatUnitPath (α₁ v) (α₂ v) (h12 v), continuous_concatUnitPath α₁ α₂ h12⟩
  have h123 : ∀ v : V, α₁₂ v 1 = α₃ v 0 := fun v ↦ by
    change concatUnitPath (α₁ v) (α₂ v) (h12 v) 1 = (H (0, mapV v)).2.1
    rw [concatUnitPath_one]
    exact (congrArg (fun p : X × (f '' B) ↦ p.2.1) (H.apply_zero (mapV v))).symm
  let planner : C(V, C(I, Y)) :=
    ⟨fun v ↦ concatUnitPath (α₁₂ v) (α₃ v) (h123 v), continuous_concatUnitPath α₁₂ α₃ h123⟩
  refine ⟨planner, fun v ↦ ⟨?_, ?_⟩⟩
  · change concatUnitPath (α₁₂ v) (α₃ v) (h123 v) 0 = f v.1.1
    rw [concatUnitPath_zero]
    change concatUnitPath (α₁ v) (α₂ v) (h12 v) 0 = f v.1.1
    rw [concatUnitPath_zero]
    change f ((H (unitInterval.symm 0, mapV v)).1) = f v.1.1
    rw [unitInterval.symm_zero]
    exact congrArg (fun p : X × (f '' B) ↦ f p.1) (H.apply_one (mapV v))
  · change concatUnitPath (α₁₂ v) (α₃ v) (h123 v) 1 = f v.1.2.1
    rw [concatUnitPath_one]
    change (H (1, mapV v)).2.1 = f v.1.2.1
    exact congrArg (fun p : X × (f '' B) ↦ p.2.1) (H.apply_one (mapV v))

/-- **Proposition 5.4 (Section 5, line 538)**: `TC^S(f, B) ≤ strictPavesicTargetedTC f B`
(in particular `TC^S(f, B) ≤ TC^P(f, B)` whenever `\pi_{f(B)}` is a Hurewicz fibration). -/
theorem scottTargetedTC_le_strictPavesicTargetedTC (f : C(X, Y)) (B : Set X) :
    scottTargetedTC f B ≤ strictPavesicTargetedTC f B := by
  rw [scottTargetedTC, strictPavesicTargetedTC_def, TauCeti.strictSectionalCategory_def]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let mapXB : C(X × B, X × (f '' B)) :=
    ⟨fun q ↦ (q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩),
      continuous_fst.prodMk
        ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  refine iInf_le_of_le n
    (iInf_le (fun _ : Nonempty (TargetedScottCover f B n) ↦ (n : ℕ∞)) ⟨{
      opens := fun i ↦ Opens.comap mapXB (c.opens i)
      iUnion_eq := by
        refine eq_univ_of_forall fun q ↦ ?_
        obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (mapXB q)))
        exact mem_iUnion.mpr ⟨i, hi⟩
      hasPlanner := fun i ↦ ?_ }⟩)
  obtain ⟨s, hs⟩ := c.hasStrictSection i
  let V := Opens.comap mapXB (c.opens i)
  let mapV : C(V, c.opens i) := ⟨fun v ↦ ⟨mapXB v.1, v.2⟩, by fun_prop⟩
  let planner : C(V, C(I, Y)) :=
    ⟨fun v ↦ f.comp (s (mapV v)).1,
      (continuous_postcomp f).comp (continuous_subtype_val.comp (s.comp mapV).continuous)⟩
  refine ⟨planner, fun v ↦ ⟨?_, ?_⟩⟩
  · have hs₀ : (s (mapV v)).1 0 = v.1.1 :=
      congrArg Prod.fst (ContinuousMap.congr_fun hs (mapV v))
    change f ((s (mapV v)).1 0) = f v.1.1
    rw [hs₀]
  · exact congrArg (fun p : X × (f '' B) ↦ p.2.1) (ContinuousMap.congr_fun hs (mapV v))

/-- **Proposition 5.5 (Section 5, line 552)**:
`TC^S(f, B) ≤ \min {TC(X, B), TC(Y, f(B))}`. -/
theorem scottTargetedTC_le_min_shortRelativeTC (f : C(X, Y)) (B : Set X) :
    scottTargetedTC f B ≤ min (shortRelativeTC X B) (shortRelativeTC Y (f '' B)) := by
  refine le_min ?_ ?_
  · rw [← scottTargetedTC_id_eq X B, scottTargetedTC_eq_homotopicDistance₂,
      scottTargetedTC_eq_homotopicDistance₂, homotopicDistance₂_def, homotopicDistance₂_def]
    have hfun : (fun b : Bool ↦ cond b
        (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
        (f.comp (ContinuousMap.fst : C(X × B, X)))) =
        fun b : Bool ↦ f.comp (cond b
          ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B)))
          (ContinuousMap.fst : C(X × B, X))) :=
      funext fun b ↦ by cases b <;> rfl
    rw [hfun]
    exact homotopicDistance_comp_left_le f _
  · rw [← scottTargetedTC_id_eq Y (f '' B), scottTargetedTC_eq_homotopicDistance₂,
      scottTargetedTC_eq_homotopicDistance₂, homotopicDistance₂_def, homotopicDistance₂_def]
    let mapFB : C(X × B, Y × (f '' B)) :=
      ⟨fun q ↦ (f q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩),
        (f.continuous.comp continuous_fst).prodMk
          ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
    have hfun : (fun b : Bool ↦ cond b
        (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
        (f.comp (ContinuousMap.fst : C(X × B, X)))) =
        fun b : Bool ↦ (cond b
          ((ContinuousMap.id Y).comp ((subtypeVal (f '' B)).comp
            (ContinuousMap.snd : C(Y × (f '' B), _))))
          ((ContinuousMap.id Y).comp (ContinuousMap.fst : C(Y × (f '' B), Y)))).comp mapFB :=
      funext fun b ↦ by cases b <;> rfl
    rw [hfun]
    exact homotopicDistance_comp_right_le _ mapFB

/-- **Proposition 5.6 (Section 5, line 571)**:
`TC^S(g \circ f, B) ≤ \min {TC^S(f, B), TC^S(g, f(B))}`. -/
theorem scottTargetedTC_comp_le (f : C(X, Y)) (g : C(Y, Z)) (B : Set X) :
    scottTargetedTC (g.comp f) B ≤ min (scottTargetedTC f B) (scottTargetedTC g (f '' B)) := by
  refine le_min ?_ ?_
  · rw [scottTargetedTC_eq_homotopicDistance₂, scottTargetedTC_eq_homotopicDistance₂,
      homotopicDistance₂_def, homotopicDistance₂_def]
    have hfun : (fun b : Bool ↦ cond b
        ((g.comp f).comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
        ((g.comp f).comp (ContinuousMap.fst : C(X × B, X)))) =
        fun b : Bool ↦ g.comp (cond b
          (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
          (f.comp (ContinuousMap.fst : C(X × B, X)))) :=
      funext fun b ↦ by cases b <;> rfl
    rw [hfun]
    exact homotopicDistance_comp_left_le g _
  · rw [scottTargetedTC_eq_homotopicDistance₂, scottTargetedTC_eq_homotopicDistance₂,
      homotopicDistance₂_def, homotopicDistance₂_def]
    let mapFB : C(X × B, Y × (f '' B)) :=
      ⟨fun q ↦ (f q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩),
        (f.continuous.comp continuous_fst).prodMk
          ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
    have hfun : (fun b : Bool ↦ cond b
        ((g.comp f).comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
        ((g.comp f).comp (ContinuousMap.fst : C(X × B, X)))) =
        fun b : Bool ↦ (cond b
          (g.comp ((subtypeVal (f '' B)).comp (ContinuousMap.snd : C(Y × (f '' B), _))))
          (g.comp (ContinuousMap.fst : C(Y × (f '' B), Y)))).comp mapFB :=
      funext fun b ↦ by cases b <;> rfl
    rw [hfun]
    exact homotopicDistance_comp_right_le _ mapFB

/-- Composite map along a finite chain `X_0 → X_1 → ⋯ → X_n` (Section 5, line 588). -/
@[expose] def compChain : ∀ {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)],
    (∀ i : Fin n, C(X i.castSucc, X i.succ)) → C(X 0, X (Fin.last n))
  | 0, X, _, _ => ContinuousMap.id (X 0)
  | n + 1, X, _, fs =>
    (fs (Fin.last n)).comp
      (compChain (fun i : Fin (n + 1) ↦ X i.castSucc) (fun i : Fin n ↦ fs i.castSucc))

/-- Forward image of `B : Set (X 0)` at stage `k : Fin (n + 1)` along a chain of maps. -/
@[expose] def imageChain : ∀ {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)],
    (∀ i : Fin n, C(X i.castSucc, X i.succ)) → Set (X 0) → (k : Fin (n + 1)) → Set (X k)
  | 0, _, _, _, B, k => Fin.lastCases B (fun j ↦ j.elim0) k
  | n + 1, X, _, fs, B, k =>
    Fin.lastCases
      ((fs (Fin.last n)) '' imageChain (fun i : Fin (n + 1) ↦ X i.castSucc)
        (fun i : Fin n ↦ fs i.castSucc) B (Fin.last n))
      (fun j ↦ imageChain (fun i : Fin (n + 1) ↦ X i.castSucc)
        (fun i : Fin n ↦ fs i.castSucc) B j)
      k

private lemma imageChain_last :
    ∀ {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)]
      (fs : ∀ i : Fin n, C(X i.castSucc, X i.succ)) (B : Set (X 0)),
      (compChain X fs) '' B = imageChain X fs B (Fin.last n)
  | 0, _, _, _, B => by
    simp only [compChain, imageChain, ContinuousMap.coe_id, Set.image_id, Fin.lastCases_last]
  | m + 1, X, _, fs, B => by
    let X' : Fin (m + 1) → Type _ := fun j ↦ X j.castSucc
    let fs' : ∀ j : Fin m, C(X' j.castSucc, X' j.succ) := fun j ↦ fs j.castSucc
    have ih : (compChain X' fs') '' B = imageChain X' fs' B (Fin.last m) :=
      imageChain_last X' fs' B
    simp only [compChain, imageChain, Fin.lastCases_last, ← ih, X', fs']
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨compChain X' fs' x, ⟨x, hx, rfl⟩, hxy⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hxy⟩ ↦ ⟨x, hx, hxy⟩⟩

/-- **`n`-fold composition inequality (Section 5, line 588)**:
`TC^S(f_n \circ ⋯ \circ f_1, B) ≤ \min_i TC^S(f_i, f_{i-1} \circ ⋯ \circ f_1(B))`. -/
theorem scottTargetedTC_compChain_le :
    ∀ {n : ℕ} (X : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)]
      (fs : ∀ i : Fin n, C(X i.castSucc, X i.succ)) (B : Set (X 0)),
      scottTargetedTC (compChain X fs) B ≤
        ⨅ i : Fin n, scottTargetedTC (fs i) (imageChain X fs B i.castSucc)
  | 0, _, _, _, _ => by
    simp
  | n + 1, X, _, fs, B => by
    refine le_iInf fun i ↦ ?_
    let X' : Fin (n + 1) → Type _ := fun j ↦ X j.castSucc
    let fs' : ∀ j : Fin n, C(X' j.castSucc, X' j.succ) := fun j ↦ fs j.castSucc
    have hcomp := scottTargetedTC_comp_le (compChain X' fs') (fs (Fin.last n)) B
    induction i using Fin.lastCases with
    | last =>
      have himg : (compChain X' fs') '' B = imageChain X' fs' B (Fin.last n) :=
        imageChain_last X' fs' B
      have hcast : imageChain X fs B (Fin.last n).castSucc =
          imageChain X' fs' B (Fin.last n) := by
        simp [imageChain, Fin.lastCases_castSucc, X', fs']
      rw [hcast, ← himg]
      exact hcomp.trans (min_le_right _ _)
    | cast j =>
      have ih := scottTargetedTC_compChain_le X' fs' B
      have hcast : imageChain X fs B j.castSucc.castSucc = imageChain X' fs' B j.castSucc := by
        simp [imageChain, Fin.lastCases_castSucc, X', fs']
      rw [hcast]
      exact (hcomp.trans (min_le_left _ _)).trans (ih.trans (iInf_le _ j))

private def prodSubspaceHomeomorph (B : Set X) (D : Set Z) :
    (X × Z) × (B ×ˢ D) ≃ₜ (X × B) × (Z × D) where
  toFun q := ((q.1.1, ⟨q.2.1.1, q.2.2.1⟩), (q.1.2, ⟨q.2.1.2, q.2.2.2⟩))
  invFun p := ((p.1.1, p.2.1), ⟨(p.1.2.1, p.2.2.1), ⟨p.1.2.2, p.2.2.2⟩⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  continuous_invFun :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)

/-- **Proposition 5.7 (Section 5, line 595)**: when `X × B` and `Z × D` are normal,
`TC^S(f × g, B × D) ≤ TC^S(f, B) + TC^S(g, D)`. -/
theorem scottTargetedTC_prodMap_le (f : C(X, Y)) (g : C(Z, W)) (B : Set X) (D : Set Z)
    [NormalSpace (X × B)] [NormalSpace (Z × D)] :
    scottTargetedTC (f.prodMap g) (B ×ˢ D) ≤
      scottTargetedTC f B + scottTargetedTC g D := by
  let e := prodSubspaceHomeomorph B D
  let eMap : C((X × Z) × (B ×ˢ D), (X × B) × (Z × D)) := homeomorphToContinuousMap e
  rw [scottTargetedTC_eq_homotopicDistance₂, scottTargetedTC_eq_homotopicDistance₂,
    scottTargetedTC_eq_homotopicDistance₂, homotopicDistance₂_def, homotopicDistance₂_def,
    homotopicDistance₂_def]
  let fB : Bool → C(X × B, Y) := fun b ↦ cond b
    (f.comp ((subtypeVal B).comp (ContinuousMap.snd : C(X × B, B))))
    (f.comp (ContinuousMap.fst : C(X × B, X)))
  let gD : Bool → C(Z × D, W) := fun b ↦ cond b
    (g.comp ((subtypeVal D).comp (ContinuousMap.snd : C(Z × D, D))))
    (g.comp (ContinuousMap.fst : C(Z × D, Z)))
  have hcomp : ∀ b : Bool,
      ((fB b).prodMap (gD b)).comp eMap =
        (cond b
          ((f.prodMap g).comp ((subtypeVal (B ×ˢ D)).comp
            (ContinuousMap.snd : C((X × Z) × (B ×ˢ D), _))))
          ((f.prodMap g).comp (ContinuousMap.fst : C((X × Z) × (B ×ˢ D), X × Z)))) := by
    intro b
    cases b <;> ext q <;> rfl
  have hcongr := homotopicDistance_congr_homotopic
    (f := fun b : Bool ↦ cond b
      ((f.prodMap g).comp ((subtypeVal (B ×ˢ D)).comp
        (ContinuousMap.snd : C((X × Z) × (B ×ˢ D), _))))
      ((f.prodMap g).comp (ContinuousMap.fst : C((X × Z) × (B ×ˢ D), X × Z))))
    (g := fun b : Bool ↦ ((fB b).prodMap (gD b)).comp eMap)
    (fun b ↦ (hcomp b) ▸ Homotopic.refl _)
  rw [hcongr]
  exact (homotopicDistance_comp_right_le (fun b ↦ (fB b).prodMap (gD b)) eMap).trans
    (homotopicDistance_prodMap_le fB gD)

end TargetedScottComparisons

/-! ### 2. Section 6: Higher Complexity `TC_n(f)` and Higher Targeted Complexity `TC_n(f, B)` -/

/-- Coordinate projection `\pi_i : X^n × B^n → X × B` onto the `i`-th pair (Section 6,
Definition 6.3 ). -/
@[expose] def higherTargetedProj (n : ℕ) (X : Type*) [TopologicalSpace X] (B : Set X)
    (i : Fin n) : C((Fin n → X) × (Fin n → B), X × B) where
  toFun p := (p.1 i, p.2 i)
  continuous_toFun :=
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)

theorem higherTargetedProj_apply (n : ℕ) (X : Type*) [TopologicalSpace X]
    (B : Set X) (i : Fin n) (p : (Fin n → X) × (Fin n → B)) :
    higherTargetedProj n X B i p = (p.1 i, p.2 i) := rfl

section HigherMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **`n`-dimensional higher complexity of a map** `TC_n(f) := D(f p_1, …, f p_n)`
(Aghili--Mirebrahimi--Babaee, Section 6, Definition 6.1). -/
public noncomputable abbrev higherMapTC (n : ℕ) (f : C(X, Y)) : ℕ∞ :=
  TauCeti.fibrationHigherTopologicalComplexityDist n f

/-- **Remark 6.2 (Section 6, line 621)**: if `f \simeq g`, then `TC_n(f) = TC_n(g)`. -/
theorem higherMapTC_congr_homotopic (n : ℕ) {f g : C(X, Y)} (hfg : f.Homotopic g) :
    higherMapTC n f = higherMapTC n g := by
  rw [higherMapTC, higherMapTC,
    TauCeti.fibrationHigherTopologicalComplexityDist_def,
    TauCeti.fibrationHigherTopologicalComplexityDist_def,
    TauCeti.fibrationHigherTopologicalComplexityDistCount_def,
    TauCeti.fibrationHigherTopologicalComplexityDistCount_def,
    ← homotopicDistance_def, ← homotopicDistance_def]
  exact homotopicDistance_congr_homotopic fun _ ↦ hfg.comp (Homotopic.refl _)

/-- **Section 6 remark (line 617)**: `TC_2(f) = TC^S(f)`. -/
theorem higherMapTC_two_eq_scottMapTC (f : C(X, Y)) :
    higherMapTC 2 f = scottMapTC f := by
  let e : (Fin 2 → X) ≃ₜ X × X := Homeomorph.piFinTwo (fun _ ↦ X)
  let eMap : C(Fin 2 → X, X × X) := homeomorphToContinuousMap e
  let eSymmMap : C(X × X, Fin 2 → X) := homeomorphToContinuousMap e.symm
  let gBool : Bool → C(X × X, Y) := fun b ↦
    cond b (f.comp ContinuousMap.snd) (f.comp ContinuousMap.fst)
  rw [higherMapTC, TauCeti.fibrationHigherTopologicalComplexityDist_def,
    TauCeti.fibrationHigherTopologicalComplexityDistCount_def, ← homotopicDistance_def,
    scottMapTC_eq_homotopicDistance₂, homotopicDistance₂_def]
  refine le_antisymm ?_ ?_
  · have hcomp : ∀ i : Fin 2,
        (gBool (decide (i = 1))).comp eMap =
          f.comp (ContinuousMap.eval i : C(Fin 2 → X, X)) := by
      intro i
      fin_cases i <;> ext x <;> rfl
    have h1 := homotopicDistance_congr_homotopic
      (f := fun i : Fin 2 ↦ f.comp (ContinuousMap.eval i : C(Fin 2 → X, X)))
      (g := fun i : Fin 2 ↦ (gBool (decide (i = 1))).comp eMap)
      (fun i ↦ (hcomp i) ▸ Homotopic.refl _)
    rw [h1]
    exact (homotopicDistance_comp_right_le (fun i : Fin 2 ↦ gBool (decide (i = 1))) eMap).trans
      (homotopicDistance_reindex_le gBool (fun i : Fin 2 ↦ decide (i = 1)))
  · have hcomp : ∀ b : Bool,
        (f.comp (ContinuousMap.eval (cond b 1 0) : C(Fin 2 → X, X))).comp eSymmMap = gBool b := by
      intro b
      cases b <;> ext q <;> rfl
    have h1 := homotopicDistance_congr_homotopic
      (f := gBool)
      (g := fun b : Bool ↦
        (f.comp (ContinuousMap.eval (cond b 1 0) : C(Fin 2 → X, X))).comp eSymmMap)
      (fun b ↦ (hcomp b) ▸ Homotopic.refl _)
    rw [h1]
    exact (homotopicDistance_comp_right_le
      (fun b : Bool ↦ f.comp (ContinuousMap.eval (cond b 1 0) : C(Fin 2 → X, X)))
      eSymmMap).trans
      (homotopicDistance_reindex_le
        (fun i : Fin 2 ↦ f.comp (ContinuousMap.eval i : C(Fin 2 → X, X)))
        (fun b : Bool ↦ cond b 1 0))

end HigherMap

/-- **Section 6 remark (Definition 6.1, line 617)**: `TC_n(id_X) = TC_n(X)`. -/
@[simp] theorem higherMapTC_id_eq (n : ℕ) (X : Type*) [TopologicalSpace X] :
    higherMapTC n (ContinuousMap.id X) = TauCeti.higherTopologicalComplexity X n := by
  rw [higherMapTC, TauCeti.fibrationHigherTopologicalComplexityDist_def,
    TauCeti.fibrationHigherTopologicalComplexityDistCount_id_eq,
    TauCeti.higherTopologicalComplexity_def]

section HigherTargeted

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

/-- Restricted pair map `\bar{f} := f × f|_B : X × B → Y × f(B)` (Section 6, line 630). -/
@[expose] def pairRestrictedMap (f : C(X, Y)) (B : Set X) : C(X × B, Y × (f '' B)) where
  toFun q := (f q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩)
  continuous_toFun :=
    (f.continuous.comp continuous_fst).prodMk
      ((f.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem pairRestrictedMap_apply (f : C(X, Y)) (B : Set X) (q : X × B) :
    pairRestrictedMap f B q = (f q.1, ⟨f q.2.1, ⟨q.2.1, q.2.2, rfl⟩⟩) := rfl

/-- **`n`-dimensional higher targeted complexity of a map**
`TC_n(f, B) := D(\bar{f} \pi_1, …, \bar{f} \pi_n)`
(Aghili--Mirebrahimi--Babaee, Section 6, Definition 6.3 ). -/
@[expose] noncomputable def higherTargetedMapTC (n : ℕ) (f : C(X, Y)) (B : Set X) : ℕ∞ :=
  homotopicDistance (fun i : Fin n ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i))

theorem higherTargetedMapTC_def (n : ℕ) (f : C(X, Y)) (B : Set X) :
    higherTargetedMapTC n f B =
      homotopicDistance
        (fun i : Fin n ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i)) := rfl

/-- When `B = ∅`, `TC_n(f, ∅) = 0`. -/
@[simp] theorem higherTargetedMapTC_empty (n : ℕ) (f : C(X, Y)) :
    higherTargetedMapTC n f ∅ = 0 := by
  cases n with
  | zero =>
    rw [higherTargetedMapTC, homotopicDistance_eq_zero_iff]
    intro a
    exact a.elim0
  | succ k =>
    have : IsEmpty ((Fin (k + 1) → X) × (Fin (k + 1) → (∅ : Set X))) :=
      ⟨fun p ↦ (p.2 0).2⟩
    exact homotopicDistance_of_isEmpty _

/-- **Repaired homotopy invariance of `TC_n(f, B)` (Section 6, line 652)**: if `H` is a
homotopy between `f` and `g` preserving the target image (`f '' B = g '' B` and
`H (t, b) ∈ f '' B` for all `t ∈ I` and `b ∈ B`), then `TC_n(f, B) = TC_n(g, B)`. -/
theorem higherTargetedMapTC_congr_homotopic_pair (n : ℕ) {f g : C(X, Y)}
    (H : f.Homotopy g) (B : Set X) (himg : f '' B = g '' B)
    (hmem : ∀ (t : I) (b : B), H (t, b.1) ∈ f '' B) :
    higherTargetedMapTC n f B = higherTargetedMapTC n g B := by
  let eSet : (f '' B : Set Y) ≃ₜ (g '' B : Set Y) := Homeomorph.setCongr himg
  let eCod : Y × (f '' B) ≃ₜ Y × (g '' B) := (Homeomorph.refl Y).prodCongr eSet
  let eCodMap : C(Y × (f '' B), Y × (g '' B)) := homeomorphToContinuousMap eCod
  let eCodSymmMap : C(Y × (g '' B), Y × (f '' B)) := homeomorphToContinuousMap eCod.symm
  rw [higherTargetedMapTC, higherTargetedMapTC]
  have h1 : homotopicDistance
      (fun i : Fin n ↦ eCodMap.comp
        ((pairRestrictedMap f B).comp (higherTargetedProj n X B i))) =
      homotopicDistance
        (fun i : Fin n ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i)) := by
    refine le_antisymm (homotopicDistance_comp_left_le eCodMap _) ?_
    have hsymm : ∀ i : Fin n,
        eCodSymmMap.comp (eCodMap.comp
          ((pairRestrictedMap f B).comp (higherTargetedProj n X B i))) =
        (pairRestrictedMap f B).comp (higherTargetedProj n X B i) := fun i ↦
      ContinuousMap.ext fun p ↦ eCod.symm_apply_apply _
    have hcongr := homotopicDistance_congr_homotopic
      (f := fun i : Fin n ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i))
      (g := fun i : Fin n ↦ eCodSymmMap.comp (eCodMap.comp
        ((pairRestrictedMap f B).comp (higherTargetedProj n X B i))))
      (fun i ↦ (hsymm i) ▸ Homotopic.refl _)
    rw [hcongr]
    exact homotopicDistance_comp_left_le eCodSymmMap _
  have hpair : ∀ i : Fin n,
      (eCodMap.comp
        ((pairRestrictedMap f B).comp (higherTargetedProj n X B i))).Homotopic
        ((pairRestrictedMap g B).comp (higherTargetedProj n X B i)) := fun i ↦ by
    refine ⟨{
      toFun := fun p ↦
        (H (p.1, p.2.1 i), ⟨H (p.1, (p.2.2 i).1), himg ▸ hmem p.1 (p.2.2 i)⟩)
      continuous_toFun :=
        (H.continuous.comp (continuous_fst.prodMk
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).prodMk
          ((H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd))))).subtype_mk _)
      map_zero_left := fun p ↦ Prod.ext (H.apply_zero _) (Subtype.ext (H.apply_zero _))
      map_one_left := fun p ↦ Prod.ext (H.apply_one _) (Subtype.ext (H.apply_one _)) }⟩
  rw [← h1]
  exact homotopicDistance_congr_homotopic hpair

/-- **Proposition 6.4 (Section 6, line 658)**:
`TC_n(g \circ f, B) ≤ TC_n(f, B)`. -/
theorem higherTargetedMapTC_comp_le (n : ℕ) (f : C(X, Y)) (g : C(Y, Z)) (B : Set X) :
    higherTargetedMapTC n (g.comp f) B ≤ higherTargetedMapTC n f B := by
  have hgMem : ∀ y : (f '' B : Set Y), g y.1 ∈ (g.comp f) '' B := fun y ↦ by
    obtain ⟨b, hb, hgb⟩ := y.2
    exact ⟨b, hb, congrArg g hgb⟩
  let gBar : C(Y × (f '' B), Z × ((g.comp f) '' B)) :=
    g.prodMap ⟨fun y ↦ ⟨g y.1, hgMem y⟩,
      (g.continuous.comp continuous_subtype_val).subtype_mk hgMem⟩
  have hcomp : ∀ i : Fin n,
      (pairRestrictedMap (g.comp f) B).comp (higherTargetedProj n X B i) =
        gBar.comp ((pairRestrictedMap f B).comp (higherTargetedProj n X B i)) := fun i ↦
    ContinuousMap.ext fun _ ↦ rfl
  rw [higherTargetedMapTC, higherTargetedMapTC]
  have hcongr := homotopicDistance_congr_homotopic
    (f := fun i : Fin n ↦ (pairRestrictedMap (g.comp f) B).comp (higherTargetedProj n X B i))
    (g := fun i : Fin n ↦ gBar.comp ((pairRestrictedMap f B).comp (higherTargetedProj n X B i)))
    (fun i ↦ (hcomp i) ▸
      Homotopic.refl ((pairRestrictedMap (g.comp f) B).comp (higherTargetedProj n X B i)))
  rw [hcongr]
  exact homotopicDistance_comp_left_le gBar
    (fun i : Fin n ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i))

private def higherTargetedProdHomeomorph (n : ℕ) (B : Set X) (D : Set Z) :
    ((Fin n → X × Z) × (Fin n → B ×ˢ D)) ≃ₜ
      ((Fin n → X) × (Fin n → B)) × ((Fin n → Z) × (Fin n → D)) where
  toFun p := ((fun i ↦ (p.1 i).1, fun i ↦ ⟨(p.2 i).1.1, (p.2 i).2.1⟩),
    (fun i ↦ (p.1 i).2, fun i ↦ ⟨(p.2 i).1.2, (p.2 i).2.2⟩))
  invFun q := (fun i ↦ (q.1.1 i, q.2.1 i),
    fun i ↦ ⟨((q.1.2 i).1, (q.2.2 i).1), ⟨(q.1.2 i).2, (q.2.2 i).2⟩⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_pi fun i ↦ continuous_fst.comp ((continuous_apply i).comp continuous_fst)).prodMk
      (continuous_pi fun i ↦ ((continuous_fst.comp (continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd))).subtype_mk _))).prodMk
      ((continuous_pi fun i ↦ continuous_snd.comp ((continuous_apply i).comp continuous_fst)).prodMk
        (continuous_pi fun i ↦ ((continuous_snd.comp (continuous_subtype_val.comp
          ((continuous_apply i).comp continuous_snd))).subtype_mk _)))
  continuous_invFun :=
    (continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_pi fun i ↦ (((continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_fst))).prodMk
        (continuous_subtype_val.comp ((continuous_apply i).comp
          (continuous_snd.comp continuous_snd)))).subtype_mk _))

private def prodTargetedBaseHomeomorph (f : C(X, Y)) (g : C(Z, W)) (B : Set X) (D : Set Z) :
    (Y × W) × ((f.prodMap g) '' (B ×ˢ D)) ≃ₜ (Y × (f '' B)) × (W × (g '' D)) where
  toFun q :=
    have himg : (f.prodMap g) '' (B ×ˢ D) = (f '' B) ×ˢ (g '' D) :=
      Set.prodMap_image_prod (⇑f) (⇑g) B D
    have hmem : q.2.1 ∈ (f '' B) ×ˢ (g '' D) := himg ▸ q.2.2
    ((q.1.1, ⟨q.2.1.1, hmem.1⟩), (q.1.2, ⟨q.2.1.2, hmem.2⟩))
  invFun p :=
    have himg : (f.prodMap g) '' (B ×ˢ D) = (f '' B) ×ˢ (g '' D) :=
      Set.prodMap_image_prod (⇑f) (⇑g) B D
    ((p.1.1, p.2.1), ⟨(p.1.2.1, p.2.2.1), himg ▸ ⟨p.1.2.2, p.2.2.2⟩⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  continuous_invFun :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).subtype_mk _)

/-- **Proposition 6.5 (Section 6, line 676)**: when `(Fin n → X) × (Fin n → B)` and
`(Fin n → Z) × (Fin n → D)` are normal, `TC_n(f × g, B × D) ≤ TC_n(f, B) + TC_n(g, D)`. -/
theorem higherTargetedMapTC_prodMap_le (n : ℕ) (f : C(X, Y)) (g : C(Z, W))
    (B : Set X) (D : Set Z)
    [NormalSpace ((Fin n → X) × (Fin n → B))] [NormalSpace ((Fin n → Z) × (Fin n → D))] :
    higherTargetedMapTC n (f.prodMap g) (B ×ˢ D) ≤
      higherTargetedMapTC n f B + higherTargetedMapTC n g D := by
  let eDom := higherTargetedProdHomeomorph n B D
  let eDomMap : C((Fin n → X × Z) × (Fin n → B ×ˢ D),
      ((Fin n → X) × (Fin n → B)) × ((Fin n → Z) × (Fin n → D))) :=
    homeomorphToContinuousMap eDom
  let eCod : (Y × W) × ((f.prodMap g) '' (B ×ˢ D)) ≃ₜ (Y × (f '' B)) × (W × (g '' D)) :=
    prodTargetedBaseHomeomorph f g B D
  let eCodMap : C((Y × W) × ((f.prodMap g) '' (B ×ˢ D)), (Y × (f '' B)) × (W × (g '' D))) :=
    homeomorphToContinuousMap eCod
  let eCodSymmMap : C((Y × (f '' B)) × (W × (g '' D)), (Y × W) × ((f.prodMap g) '' (B ×ˢ D))) :=
    homeomorphToContinuousMap eCod.symm
  let h : Fin n → C((Fin n → X) × (Fin n → B), Y × (f '' B)) :=
    fun i ↦ (pairRestrictedMap f B).comp (higherTargetedProj n X B i)
  let k : Fin n → C((Fin n → Z) × (Fin n → D), W × (g '' D)) :=
    fun i ↦ (pairRestrictedMap g D).comp (higherTargetedProj n Z D i)
  have hcomm : ∀ i : Fin n,
      eCodMap.comp
          ((pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
            (higherTargetedProj n (X × Z) (B ×ˢ D) i)) =
        ((h i).prodMap (k i)).comp eDomMap := fun i ↦
    ContinuousMap.ext fun _ ↦ rfl
  rw [higherTargetedMapTC, higherTargetedMapTC, higherTargetedMapTC]
  have h1 : homotopicDistance
      (fun i : Fin n ↦ eCodMap.comp
        ((pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
          (higherTargetedProj n (X × Z) (B ×ˢ D) i))) =
      homotopicDistance
        (fun i : Fin n ↦ (pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
          (higherTargetedProj n (X × Z) (B ×ˢ D) i)) := by
    refine le_antisymm (homotopicDistance_comp_left_le eCodMap _) ?_
    have hsymm : ∀ i : Fin n,
        eCodSymmMap.comp (eCodMap.comp
          ((pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
            (higherTargetedProj n (X × Z) (B ×ˢ D) i))) =
        (pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
          (higherTargetedProj n (X × Z) (B ×ˢ D) i) := fun i ↦
      ContinuousMap.ext fun p ↦ eCod.symm_apply_apply _
    have hcongr := homotopicDistance_congr_homotopic
      (f := fun i : Fin n ↦ (pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
        (higherTargetedProj n (X × Z) (B ×ˢ D) i))
      (g := fun i : Fin n ↦ eCodSymmMap.comp (eCodMap.comp
        ((pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
          (higherTargetedProj n (X × Z) (B ×ˢ D) i))))
      (fun i ↦ (hsymm i) ▸ Homotopic.refl _)
    rw [hcongr]
    exact homotopicDistance_comp_left_le eCodSymmMap _
  rw [← h1]
  have h2 := homotopicDistance_congr_homotopic
    (f := fun i : Fin n ↦ eCodMap.comp
      ((pairRestrictedMap (f.prodMap g) (B ×ˢ D)).comp
        (higherTargetedProj n (X × Z) (B ×ˢ D) i)))
    (g := fun i : Fin n ↦ ((h i).prodMap (k i)).comp eDomMap)
    (fun i ↦ (hcomm i) ▸ Homotopic.refl _)
  rw [h2]
  exact (homotopicDistance_comp_right_le (fun i ↦ (h i).prodMap (k i)) eDomMap).trans
    (homotopicDistance_prodMap_le h k)

/-- **Proposition 6.6 (Section 6, line 703)**:
`TC_n(f, B) ≤ TC_{n+1}(f, B)`. -/
theorem higherTargetedMapTC_le_succ (n : ℕ) (f : C(X, Y)) (B : Set X) :
    higherTargetedMapTC n f B ≤ higherTargetedMapTC (n + 1) f B := by
  cases n with
  | zero =>
    have h0 : higherTargetedMapTC 0 f B = 0 := by
      rw [higherTargetedMapTC, homotopicDistance_eq_zero_iff]
      intro a
      exact a.elim0
    rw [h0]
    exact bot_le
  | succ m =>
    let emb : C((Fin (m + 1) → X) × (Fin (m + 1) → B),
        (Fin (m + 2) → X) × (Fin (m + 2) → B)) :=
      ⟨fun p ↦ (fun i ↦ Fin.lastCases (p.1 0) p.1 i, fun i ↦ Fin.lastCases (p.2 0) p.2 i), by
        refine (continuous_pi (A := fun _ : Fin (m + 2) ↦ X) fun i ↦ ?_).prodMk
          (continuous_pi (A := fun _ : Fin (m + 2) ↦ B) fun i ↦ ?_)
        · induction i using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last]
            exact (continuous_apply (A := fun _ : Fin (m + 1) ↦ X) (0 : Fin (m + 1))).comp
              continuous_fst
          | cast j =>
            simp only [Fin.lastCases_castSucc]
            exact (continuous_apply (A := fun _ : Fin (m + 1) ↦ X) j).comp continuous_fst
        · induction i using Fin.lastCases with
          | last =>
            simp only [Fin.lastCases_last]
            exact (continuous_apply (A := fun _ : Fin (m + 1) ↦ B) (0 : Fin (m + 1))).comp
              continuous_snd
          | cast j =>
            simp only [Fin.lastCases_castSucc]
            exact (continuous_apply (A := fun _ : Fin (m + 1) ↦ B) j).comp continuous_snd⟩
    have hcomp : ∀ i : Fin (m + 1),
        ((pairRestrictedMap f B).comp (higherTargetedProj (m + 2) X B i.castSucc)).comp emb =
          (pairRestrictedMap f B).comp (higherTargetedProj (m + 1) X B i) := fun i ↦
      ContinuousMap.ext fun p ↦ by simp [emb, higherTargetedProj, pairRestrictedMap]
    rw [higherTargetedMapTC, higherTargetedMapTC]
    have h1 := homotopicDistance_castSucc_le
      (fun i : Fin (m + 2) ↦ (pairRestrictedMap f B).comp (higherTargetedProj (m + 2) X B i))
    have h2 := homotopicDistance_comp_right_le
      (fun i : Fin (m + 1) ↦
        (pairRestrictedMap f B).comp (higherTargetedProj (m + 2) X B i.castSucc)) emb
    have h3 := homotopicDistance_congr_homotopic
      (f := fun i : Fin (m + 1) ↦
        (pairRestrictedMap f B).comp (higherTargetedProj (m + 1) X B i))
      (g := fun i : Fin (m + 1) ↦
        ((pairRestrictedMap f B).comp (higherTargetedProj (m + 2) X B i.castSucc)).comp emb)
      (fun i ↦ (hcomp i) ▸ Homotopic.refl _)
    rw [h3]
    exact h2.trans h1

end HigherTargeted

end Papers.arxiv_2209_06494
