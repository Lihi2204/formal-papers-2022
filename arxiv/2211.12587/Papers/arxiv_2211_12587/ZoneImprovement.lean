module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12587.Formulation
public import Papers.arxiv_2211_12587.RegionalConstraints

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Zone Decomposition and Improvement Heuristic (Algorithm 4)

Lean 4 formalization of Section 3 Algorithm 4 from Ali Kaan Kurbanzade and Julia Gaudio, *Joint
Facility and Demand Location Problem* (`arXiv:2211.12587`, 2022-11-22), including zone
decompositions (`zoneOf`), minimum axis-aligned bounding rectangles (`boundingRect`), the repaired
sequential zone-improvement heuristic (`zoneImprovement`, `zoneImprovementNonColoc`), and
concrete witnesses documenting discrepancies in the compiled pseudocode of Algorithm 4.

## Main declarations

- **Zone decomposition and bounding rectangles**:
  `Papers.arxiv_2211_12587.zoneOf`,
  `Papers.arxiv_2211_12587.mem_zoneOf_iff`,
  `Papers.arxiv_2211_12587.zoneOf_pairwiseDisjoint`,
  `Papers.arxiv_2211_12587.biUnion_zoneOf`,
  `Papers.arxiv_2211_12587.card_zoneOf_le_of_feasible`,
  `Papers.arxiv_2211_12587.activeMaxCost_eq_sup'_zones`,
  `Papers.arxiv_2211_12587.boundingRect`,
  `Papers.arxiv_2211_12587.coords_mem_boundingRect`,
  `Papers.arxiv_2211_12587.boundingRect_minimal`,
  `Papers.arxiv_2211_12587.facilitiesInRect`,
  `Papers.arxiv_2211_12587.mem_facilitiesInRect_iff`.
- **Repaired Algorithm 4**:
  `Papers.arxiv_2211_12587.zoneImprovement`,
  `Papers.arxiv_2211_12587.zoneImprovementNonColoc`,
  `Papers.arxiv_2211_12587.zoneImprovement_sound`,
  `Papers.arxiv_2211_12587.zoneImprovement_nonColocated_sound`.
- **Literal Algorithm 4 witnesses**:
  `Papers.arxiv_2211_12587.alg4Literal_wrong_zone_subscript_witness`,
  `Papers.arxiv_2211_12587.alg4Literal_card_drop_witness`,
  `Papers.arxiv_2211_12587.alg4Literal_colocation_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22), Section 3
Algorithm 4 (, lines 334–362).

## Formalization Notes

- **Algorithm 4 (`main.tex` lines 353–360)**: (i) the comparison uses `Z_{j'}` (empty for `j' ∉ F`)
  instead of `Z_j`; (ii) excluding only `F_bar` allows selecting unprocessed facilities in `F`,
  reducing `|F_bar|` below `k`; and (iii) in the non-colocated setting, `D` is not excluded.
-/

@[expose] public section

namespace Papers.arxiv_2211_12587

open Finset

/-! ### Zone decomposition, bounding rectangles, and repaired Algorithm 4 -/

section ZoneImprovement

/-- Zone of facility `j`: located demand points `i ∈ D` assigned to `j`. -/
def zoneOf {I J : Type*} [DecidableEq J] (D : Finset I) (assign : I → J) (j : J) : Finset I :=
  D.filter (fun i ↦ assign i = j)

@[simp, grind =]
theorem mem_zoneOf_iff {I J : Type*} [DecidableEq J] {D : Finset I} {assign : I → J} {j : J}
    {i : I} : i ∈ zoneOf D assign j ↔ i ∈ D ∧ assign i = j :=
  Finset.mem_filter

theorem zoneOf_pairwiseDisjoint {I J : Type*} [DecidableEq J] (D : Finset I) (assign : I → J) :
    (Set.univ : Set J).PairwiseDisjoint (zoneOf D assign) := fun _ _ _ _ hne ↦
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    hne ((mem_zoneOf_iff.mp hi₁).2.symm.trans (mem_zoneOf_iff.mp hi₂).2)

theorem biUnion_zoneOf {I J : Type*} [DecidableEq I] [DecidableEq J] {D : Finset I}
    {F : Finset J} {assign : I → J} (hAssign : ∀ i ∈ D, assign i ∈ F) :
    F.biUnion (zoneOf D assign) = D := by
  ext i; simp only [Finset.mem_biUnion, mem_zoneOf_iff]
  exact ⟨fun ⟨_, _, hiD, _⟩ ↦ hiD, fun hiD ↦ ⟨assign i, hAssign i hiD, hiD, rfl⟩⟩

theorem card_zoneOf_le_of_feasible {I J : Type*} [DecidableEq J] {d k C : ℕ}
    {F : Finset J} {D : Finset I} {assign : I → J}
    (hFeas : IsCombinatorialFeasible d k C F D assign) {j : J} (hj : j ∈ F) :
    (zoneOf D assign j).card ≤ C :=
  ((isCombinatorialFeasible_iff_decidable.mp hFeas).2.2.2 j hj)

theorem activeMaxCost_eq_sup'_zones {I J : Type*} [DecidableEq J] (c : I → J → ℝ)
    {D : Finset I} (hD : D.Nonempty) {F : Finset J} {assign : I → J}
    (hAssign : ∀ i ∈ D, assign i ∈ F) :
    let activeF := F.filter (fun j ↦ (zoneOf D assign j).Nonempty)
    have hAct : activeF.Nonempty :=
      let ⟨i₀, hi₀⟩ := hD
      ⟨assign i₀, Finset.mem_filter.mpr ⟨hAssign i₀ hi₀, ⟨i₀, mem_zoneOf_iff.mpr ⟨hi₀, rfl⟩⟩⟩⟩
    activeMaxCost c D assign hD = activeF.attach.sup' hAct.attach (fun j ↦
      (zoneOf D assign j.1).sup' (Finset.mem_filter.mp j.2).2 (fun i ↦ c i j.1)) := by
  intro activeF hAct
  apply le_antisymm
  · rw [activeMaxCost_le_iff]; intro i hiD
    have hjMem : assign i ∈ activeF :=
      Finset.mem_filter.mpr ⟨hAssign i hiD, ⟨i, mem_zoneOf_iff.mpr ⟨hiD, rfl⟩⟩⟩
    exact (Finset.le_sup' (fun i' ↦ c i' (assign i)) (mem_zoneOf_iff.mpr ⟨hiD, rfl⟩)).trans
      (Finset.le_sup' (fun j : activeF ↦ (zoneOf D assign j.1).sup'
        (Finset.mem_filter.mp j.2).2 (fun i' ↦ c i' j.1))
        (Finset.mem_attach activeF ⟨assign i, hjMem⟩))
  · rw [Finset.sup'_le_iff]; rintro ⟨j, hj⟩ _; rw [Finset.sup'_le_iff]; intro i hiZ
    obtain ⟨hiD, rfl⟩ := mem_zoneOf_iff.mp hiZ
    exact le_activeMaxCost c D assign hD hiD

/-- Axis-aligned minimum bounding rectangle containing the coordinates of `S`. -/
def boundingRect {I : Type*} (coords : I → ℝ × ℝ) (S : Finset I) (hS : S.Nonempty) :
    Set (ℝ × ℝ) :=
  Set.Icc (S.inf' hS (fun i ↦ (coords i).1)) (S.sup' hS (fun i ↦ (coords i).1)) ×ˢ
    Set.Icc (S.inf' hS (fun i ↦ (coords i).2)) (S.sup' hS (fun i ↦ (coords i).2))

theorem coords_mem_boundingRect {I : Type*} (coords : I → ℝ × ℝ) {S : Finset I}
    (hS : S.Nonempty) {i : I} (hi : i ∈ S) : coords i ∈ boundingRect coords S hS :=
  ⟨⟨Finset.inf'_le (fun i' ↦ (coords i').1) hi, Finset.le_sup' (fun i' ↦ (coords i').1) hi⟩,
    ⟨Finset.inf'_le (fun i' ↦ (coords i').2) hi, Finset.le_sup' (fun i' ↦ (coords i').2) hi⟩⟩

theorem boundingRect_minimal {I : Type*} (coords : I → ℝ × ℝ) {S : Finset I} (hS : S.Nonempty)
    {x₀ x₁ y₀ y₁ : ℝ} (hsub : coords '' (S : Set I) ⊆ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁) :
    boundingRect coords S hS ⊆ Set.Icc x₀ x₁ ×ˢ Set.Icc y₀ y₁ := by
  rintro ⟨px, py⟩ ⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩
  exact ⟨⟨(Finset.le_inf' hS _ fun i hi ↦ (hsub ⟨i, hi, rfl⟩).1.1).trans hx_lo,
      hx_hi.trans (Finset.sup'_le hS _ fun i hi ↦ (hsub ⟨i, hi, rfl⟩).1.2)⟩,
    ⟨(Finset.le_inf' hS _ fun i hi ↦ (hsub ⟨i, hi, rfl⟩).2.1).trans hy_lo,
      hy_hi.trans (Finset.sup'_le hS _ fun i hi ↦ (hsub ⟨i, hi, rfl⟩).2.2)⟩⟩

/-- Candidate facilities lying inside rectangle `R`. -/
noncomputable def facilitiesInRect {J : Type*} [Fintype J] (coordsJ : J → ℝ × ℝ)
    (R : Set (ℝ × ℝ)) : Finset J :=
  @Finset.filter J (fun j ↦ coordsJ j ∈ R) (Classical.decPred _) Finset.univ

@[simp, grind =]
theorem mem_facilitiesInRect_iff {J : Type*} [Fintype J] {coordsJ : J → ℝ × ℝ}
    {R : Set (ℝ × ℝ)} {j : J} :
    j ∈ facilitiesInRect coordsJ R ↔ coordsJ j ∈ R := by
  classical
  simp [facilitiesInRect]

/-- Single-zone step of repaired Algorithm 4: replaces facility `j` with a minimum-radius
candidate `j'` in `boundingRect coordsI (zoneOf D assign j)` outside `F_bar ∪ rem.erase j ∪ exclude`
whenever doing so strictly reduces the maximum assignment cost of `zoneOf D assign j`. -/
noncomputable def zoneImproveStep {I J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    (D : Finset I) (exclude : Finset J) (j : J) (rem : Finset J)
    (F_bar : Finset J) (assign : I → J) : Finset J × (I → J) :=
  let Z := zoneOf D assign j
  if hZ : Z.Nonempty then
    let Rj := boundingRect coordsI Z hZ
    let cand := facilitiesInRect coordsJ Rj \ (F_bar ∪ rem.erase j ∪ exclude)
    if hCand : cand.Nonempty then
      let j' := Classical.choose
        (cand.exists_min_image (fun j'' ↦ Z.sup' hZ (fun i ↦ c i j'')) hCand)
      if Z.sup' hZ (fun i ↦ c i j') < Z.sup' hZ (fun i ↦ c i j) then
        (insert j' F_bar, fun i ↦ if assign i = j then j' else assign i)
      else (insert j F_bar, assign)
    else (insert j F_bar, assign)
  else (insert j F_bar, assign)

/-- Sequential loop applying `zoneImproveStep` across a list of open facilities. -/
noncomputable def zoneImproveLoop {I J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    (D : Finset I) (exclude : Finset J) :
    List J → Finset J → (I → J) → Finset J × (I → J)
  | [], F_bar, assign => (F_bar, assign)
  | j :: rest, F_bar, assign =>
    let res := zoneImproveStep c coordsI coordsJ D exclude j (j :: rest).toFinset F_bar assign
    zoneImproveLoop c coordsI coordsJ D exclude rest res.1 res.2

/-- Repaired sequential Algorithm 4 (`main.tex` lines 350–361): processes zones `j ∈ F` in
sequence, maintaining chosen facilities `F_bar` and remaining zones `rem`, searching `J(R_j) \
(F_bar ∪ rem.erase j)` and reassigning `Z_j` only when `max_{i ∈ Z_j} c_{ij'} < max_{i ∈ Z_j}
c_{ij}`. -/
noncomputable def zoneImprovement {I J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    (F : Finset J) (D : Finset I) (assign : I → J) : Finset J × (I → J) :=
  zoneImproveLoop c coordsI coordsJ D ∅ F.toList ∅ assign

/-- Non-colocated repaired sequential Algorithm 4 (`I = J`): additionally excludes `D` from
candidate replacement facilities so `Disjoint D F'` is preserved. -/
noncomputable def zoneImprovementNonColoc {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → J → ℝ) (coords : J → ℝ × ℝ)
    (F D : Finset J) (assign : J → J) : Finset J × (J → J) :=
  zoneImproveLoop c coords coords D D F.toList ∅ assign

private lemma zoneImproveStep_invariants {I J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    {C : ℕ} {D : Finset I} (hD : D.Nonempty) {exclude F_bar : Finset J} {j : J} {rest : List J}
    {assign : I → J}
    (hnodup : (j :: rest).Nodup)
    (hdisj : Disjoint F_bar (j :: rest).toFinset)
    (hexF : Disjoint exclude F_bar) (hexR : Disjoint exclude (j :: rest).toFinset)
    (hAssign : ∀ i ∈ D, assign i ∈ F_bar ∪ (j :: rest).toFinset)
    (hCap : ∀ q ∈ F_bar ∪ (j :: rest).toFinset, (zoneOf D assign q).card ≤ C) :
    let rem := (j :: rest).toFinset
    let res := zoneImproveStep c coordsI coordsJ D exclude j rem F_bar assign
    res.1.card = F_bar.card + 1 ∧
      Disjoint res.1 rest.toFinset ∧ Disjoint exclude res.1 ∧
      (∀ i ∈ D, res.2 i ∈ res.1 ∪ rest.toFinset) ∧
      (∀ q ∈ res.1 ∪ rest.toFinset, (zoneOf D res.2 q).card ≤ C) ∧
      activeMaxCost c D res.2 hD ≤ activeMaxCost c D assign hD := by
  intro rem res
  have hj_rest : j ∉ rest.toFinset := by
    simpa [List.mem_toFinset] using (List.nodup_cons.mp hnodup).1
  have hj_Fbar : j ∉ F_bar :=
    Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr List.mem_cons_self)
  have herase : rem.erase j = rest.toFinset := by
    ext q
    dsimp only [rem]
    simp only [Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
    exact ⟨fun ⟨hne, hq⟩ ↦ hq.resolve_left hne,
      fun hq ↦ ⟨fun h ↦ hj_rest (by simpa [h] using hq), Or.inr hq⟩⟩
  have hsub : rest.toFinset ⊆ rem := fun q hq ↦
    List.mem_toFinset.mpr (List.mem_cons_of_mem j (List.mem_toFinset.mp hq))
  have hkeep : (insert j F_bar).card = F_bar.card + 1 ∧
      Disjoint (insert j F_bar) rest.toFinset ∧ Disjoint exclude (insert j F_bar) ∧
      (∀ i ∈ D, assign i ∈ insert j F_bar ∪ rest.toFinset) ∧
      (∀ q ∈ insert j F_bar ∪ rest.toFinset, (zoneOf D assign q).card ≤ C) ∧
      activeMaxCost c D assign hD ≤ activeMaxCost c D assign hD := by
    have hunion : insert j F_bar ∪ rest.toFinset = F_bar ∪ rem := by
      ext q
      dsimp only [rem]
      simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons, List.mem_toFinset]
      tauto
    exact ⟨Finset.card_insert_of_notMem hj_Fbar,
      Finset.disjoint_insert_left.mpr ⟨hj_rest, Finset.disjoint_of_subset_right hsub hdisj⟩,
      Finset.disjoint_insert_right.mpr
        ⟨Finset.disjoint_right.mp hexR (List.mem_toFinset.mpr List.mem_cons_self), hexF⟩,
      fun i hiD ↦ hunion ▸ hAssign i hiD, fun q hq ↦ hCap q (hunion ▸ hq), le_rfl⟩
  dsimp only [res, zoneImproveStep]
  split_ifs with hZ hCand hlt
  · set Rj := boundingRect coordsI (zoneOf D assign j) hZ
    set cand := facilitiesInRect coordsJ Rj \ (F_bar ∪ rem.erase j ∪ exclude)
    set j' := Classical.choose
      (cand.exists_min_image (fun j'' ↦ (zoneOf D assign j).sup' hZ (fun i ↦ c i j'')) hCand)
    have hj'_cand : j' ∈ cand := (Classical.choose_spec (cand.exists_min_image
      (fun j'' ↦ (zoneOf D assign j).sup' hZ (fun i ↦ c i j'')) hCand)).1
    rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_union, herase] at hj'_cand
    rcases hj'_cand with ⟨-, hnot⟩
    have hj'_Fbar : j' ∉ F_bar := fun h ↦ hnot (Or.inl (Or.inl h))
    have hj'_rest : j' ∉ rest.toFinset := fun h ↦ hnot (Or.inl (Or.inr h))
    have hj'_ex : j' ∉ exclude := fun h ↦ hnot (Or.inr h)
    have hj'_ne : j' ≠ j := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    have hZ_empty : zoneOf D assign j' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hiZ ↦ by
      obtain ⟨hiD, hij'⟩ := mem_zoneOf_iff.mp hiZ
      have hiMem := hAssign i hiD; rw [hij'] at hiMem
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset] at hiMem
      rcases hiMem with hF | hEq | hr
      · exact hj'_Fbar hF
      · exact hj'_ne hEq
      · exact hj'_rest (List.mem_toFinset.mpr hr)
    let assign' : I → J := fun i ↦ if assign i = j then j' else assign i
    refine ⟨Finset.card_insert_of_notMem hj'_Fbar,
      Finset.disjoint_insert_left.mpr ⟨hj'_rest, Finset.disjoint_of_subset_right hsub hdisj⟩,
      Finset.disjoint_insert_right.mpr ⟨hj'_ex, hexF⟩, fun i hiD ↦ ?_, fun q hq ↦ ?_, ?_⟩
    · dsimp only [assign']; split_ifs with hij
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · have hiMem := hAssign i hiD
        simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset] at hiMem ⊢
        rcases hiMem with hF | hEq | hr
        · exact Or.inl (Or.inr hF)
        · exact absurd hEq hij
        · exact Or.inr hr
    · have hq_ne_j : q ≠ j := fun h ↦ by
        subst h; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hq
        rcases hq with (hEq | hjF) | hjr
        · exact hj'_ne hEq.symm
        · exact hj_Fbar hjF
        · exact hj_rest (List.mem_toFinset.mpr hjr)
      by_cases hqj' : q = j'
      · subst hqj'
        have hEqZ : zoneOf D assign' j' = zoneOf D assign j := by
          ext i; simp only [mem_zoneOf_iff, assign']; split_ifs with hij
          · exact ⟨fun ⟨hiD, _⟩ ↦ ⟨hiD, hij⟩, fun ⟨hiD, _⟩ ↦ ⟨hiD, rfl⟩⟩
          · exact ⟨fun ⟨hiD, hij'⟩ ↦ absurd (mem_zoneOf_iff.mpr ⟨hiD, hij'⟩)
              (by rw [hZ_empty]; exact Finset.notMem_empty i), fun ⟨_, h⟩ ↦ absurd h hij⟩
        rw [hEqZ]
        exact hCap j (Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self))
      · have hEqZ : zoneOf D assign' q = zoneOf D assign q := by
          ext i; simp only [mem_zoneOf_iff, assign']; split_ifs with hij
          · exact ⟨fun ⟨_, h⟩ ↦ absurd h.symm hqj',
              fun ⟨_, h⟩ ↦ absurd (hij.symm.trans h) hq_ne_j.symm⟩
          · exact Iff.rfl
        rw [hEqZ]; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hq
        rcases hq with (hEq | hF) | hr
        · exact absurd hEq hqj'
        · exact hCap q (Finset.mem_union_left _ hF)
        · exact hCap q (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_cons_of_mem j hr)))
    · rw [activeMaxCost_le_iff]; intro i hiD; dsimp only [assign']; split_ifs with hij
      · have h1 := Finset.le_sup' (fun i' ↦ c i' j') (mem_zoneOf_iff.mpr ⟨hiD, hij⟩)
        have h2 : (zoneOf D assign j).sup' hZ (fun i' ↦ c i' j) ≤ activeMaxCost c D assign hD := by
          rw [Finset.sup'_le_iff]; intro i' hiZ'
          obtain ⟨hi'D, rfl⟩ := mem_zoneOf_iff.mp hiZ'
          exact le_activeMaxCost c D assign hD hi'D
        exact (h1.trans hlt.le).trans h2
      · exact le_activeMaxCost c D assign hD hiD
  all_goals exact hkeep

private lemma zoneImproveLoop_invariants {I J : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    {C : ℕ} {D : Finset I} (hD : D.Nonempty) {exclude : Finset J}
    (remList : List J) (F_bar : Finset J) (assign : I → J)
    (hnodup : remList.Nodup) (hdisj : Disjoint F_bar remList.toFinset)
    (hexF : Disjoint exclude F_bar) (hexR : Disjoint exclude remList.toFinset)
    (hAssign : ∀ i ∈ D, assign i ∈ F_bar ∪ remList.toFinset)
    (hCap : ∀ q ∈ F_bar ∪ remList.toFinset, (zoneOf D assign q).card ≤ C) :
    let res := zoneImproveLoop c coordsI coordsJ D exclude remList F_bar assign
    res.1.card = F_bar.card + remList.length ∧ Disjoint exclude res.1 ∧
      (∀ i ∈ D, res.2 i ∈ res.1) ∧
      (∀ q ∈ res.1, (zoneOf D res.2 q).card ≤ C) ∧
      activeMaxCost c D res.2 hD ≤ activeMaxCost c D assign hD := by
  induction remList generalizing F_bar assign with
  | nil =>
    simp only [zoneImproveLoop, List.length_nil, add_zero, List.toFinset_nil,
      Finset.union_empty] at *
    exact ⟨trivial, hexF, hAssign, hCap, le_rfl⟩
  | cons j rest ih =>
    rcases zoneImproveStep_invariants c coordsI coordsJ (C := C) hD hnodup hdisj hexF hexR
      hAssign hCap with ⟨hcard, hdisj', hexF', hAssign', hCap', hcost'⟩
    have hexR' : Disjoint exclude rest.toFinset := Finset.disjoint_of_subset_right
      (fun q hq ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem j (List.mem_toFinset.mp hq))) hexR
    obtain ⟨hcard'', hex'', hAssign'', hCap'', hcost''⟩ :=
      ih _ _ (List.nodup_cons.mp hnodup).2 hdisj' hexF' hexR' hAssign' hCap'
    dsimp only [zoneImproveLoop]
    refine ⟨?_, hex'', hAssign'', hCap'', hcost''.trans hcost'⟩
    rw [hcard'', hcard, List.length_cons]; omega

/-- Soundness of repaired Algorithm 4 (`zoneImprovement`): preserves combinatorial feasibility
`IsCombinatorialFeasible d k C`, preserves regional demand bounds `SatisfiesRegionalBounds R lb
ub (combToBinaryZ D)`, and never increases `activeMaxCost`. -/
theorem zoneImprovement_sound {I J Q : Type*} [Fintype J] [DecidableEq J]
    (c : I → J → ℝ) (coordsI : I → ℝ × ℝ) (coordsJ : J → ℝ × ℝ)
    {d k C : ℕ} {F : Finset J} {D : Finset I} (hD : D.Nonempty) {assign : I → J}
    (hFeas : IsCombinatorialFeasible d k C F D assign)
    {R : Q → Finset I} {lb ub : Q → ℕ}
    (hReg : SatisfiesRegionalBounds R lb ub (combToBinaryZ D)) :
    let res := zoneImprovement c coordsI coordsJ F D assign
    IsCombinatorialFeasible d k C res.1 D res.2 ∧
      SatisfiesRegionalBounds R lb ub (combToBinaryZ D) ∧
      activeMaxCost c D res.2 hD ≤ activeMaxCost c D assign hD := by
  have hComb := isCombinatorialFeasible_iff_decidable.mp hFeas
  have hToF : F.toList.toFinset = F := by ext q; simp
  have hcard : F.toList.length = k := by rw [Finset.length_toList, hComb.1]
  rcases zoneImproveLoop_invariants c coordsI coordsJ (C := C) hD (exclude := ∅)
    F.toList ∅ assign (Finset.nodup_toList F) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
    (fun i hi ↦ by simpa [hToF] using hComb.2.2.1 i hi)
    (fun q hq ↦ by rw [Finset.empty_union, hToF] at hq; exact hComb.2.2.2 q hq) with
    ⟨hcard', -, hAssign', hCap', hcost'⟩
  refine ⟨isCombinatorialFeasible_iff_decidable.mpr ⟨?_, hComb.2.1, hAssign', hCap'⟩, hReg, hcost'⟩
  dsimp only [zoneImprovement]
  rw [hcard', Finset.card_empty, zero_add, hcard]

/-- Soundness of non-colocated repaired Algorithm 4 (`zoneImprovementNonColoc`): preserves
combinatorial feasibility `IsCombinatorialFeasible d k C`, non-colocation `Disjoint D F'`,
regional bounds `SatisfiesRegionalBounds R lb ub (combToBinaryZ D)`, and never increases
`activeMaxCost`. -/
theorem zoneImprovement_nonColocated_sound {J Q : Type*} [Fintype J] [DecidableEq J]
    (c : J → J → ℝ) (coords : J → ℝ × ℝ)
    {d k C : ℕ} {F D : Finset J} (hD : D.Nonempty) {assign : J → J}
    (hFeas : IsCombinatorialFeasible d k C F D assign)
    (hDisj : Disjoint D F)
    {R : Q → Finset J} {lb ub : Q → ℕ}
    (hReg : SatisfiesRegionalBounds R lb ub (combToBinaryZ D)) :
    let res := zoneImprovementNonColoc c coords F D assign
    IsCombinatorialFeasible d k C res.1 D res.2 ∧
      Disjoint D res.1 ∧
      SatisfiesRegionalBounds R lb ub (combToBinaryZ D) ∧
      activeMaxCost c D res.2 hD ≤ activeMaxCost c D assign hD := by
  have hComb := isCombinatorialFeasible_iff_decidable.mp hFeas
  have hToF : F.toList.toFinset = F := by ext q; simp
  have hcard : F.toList.length = k := by rw [Finset.length_toList, hComb.1]
  rcases zoneImproveLoop_invariants c coords coords (C := C) hD (exclude := D)
    F.toList ∅ assign (Finset.nodup_toList F) (Finset.disjoint_empty_left _)
    (Finset.disjoint_empty_right _) (by simpa [hToF] using hDisj)
    (fun i hi ↦ by simpa [hToF] using hComb.2.2.1 i hi)
    (fun q hq ↦ by rw [Finset.empty_union, hToF] at hq; exact hComb.2.2.2 q hq) with
    ⟨hcard', hDisj', hAssign', hCap', hcost'⟩
  refine ⟨isCombinatorialFeasible_iff_decidable.mpr ⟨?_, hComb.2.1, hAssign', hCap'⟩,
    hDisj', hReg, hcost'⟩
  dsimp only [zoneImprovementNonColoc]
  rw [hcard', Finset.card_empty, zero_add, hcard]

end ZoneImprovement

/-! ### Compiled-source counterexamples for literal Algorithm 4 -/

section LiteralAlgorithm4Witnesses

private lemma mem_boundingRect_of_pair {I : Type*} (coordsI : I → ℝ × ℝ) {S : Finset I}
    (hS : S.Nonempty) {i₀ i₁ : I} (h0 : i₀ ∈ S) (h1 : i₁ ∈ S) {p : ℝ × ℝ}
    (hx : (coordsI i₀).1 ≤ p.1 ∧ p.1 ≤ (coordsI i₁).1)
    (hy : (coordsI i₀).2 ≤ p.2 ∧ p.2 ≤ (coordsI i₁).2) :
    p ∈ boundingRect coordsI S hS :=
  ⟨⟨(Finset.inf'_le (fun i ↦ (coordsI i).1) h0).trans hx.1,
      hx.2.trans (Finset.le_sup' (fun i ↦ (coordsI i).1) h1)⟩,
    ⟨(Finset.inf'_le (fun i ↦ (coordsI i).2) h0).trans hy.1,
      hy.2.trans (Finset.le_sup' (fun i ↦ (coordsI i).2) h1)⟩⟩

private lemma sup'_const_eq {I : Type*} {S : Finset I} (hS : S.Nonempty) (f : I → ℝ) (v : ℝ)
    (h : ∀ i ∈ S, f i = v) : S.sup' hS f = v :=
  le_antisymm (Finset.sup'_le hS f fun i hi ↦ (h i hi).le)
    (let ⟨i₀, hi₀⟩ := hS; (h i₀ hi₀).symm.trans_le (Finset.le_sup' f hi₀))

/-- Counterexample (a) to literal Algorithm 4 (`main.tex` line 359): literal line 359 compares
`max_{i ∈ Z_{j'}} c_{ij'} < max_{i ∈ Z_{j'}} c_{ij}` over `Z_{j'}` instead of `Z_j`. For
`j' = 1 ∉ F`, `Z_1 = ∅`, so the comparison fails even though `j' = 1 ∈ J(R_0) \ ∅` strictly reduces
zone-`0` maximum cost from `1` to `0`. -/
theorem alg4Literal_wrong_zone_subscript_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 1 else 0
    let coordsI : Fin 2 → ℝ × ℝ := ![(0, 0), (2, 2)]
    let coordsJ : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 1)]
    let F : Finset (Fin 2) := {0}
    let D : Finset (Fin 2) := {0, 1}
    let assign : Fin 2 → Fin 2 := fun _ ↦ 0
    have hZ0 : (zoneOf D assign 0).Nonempty := ⟨0, by simp [zoneOf, D, assign]⟩
    IsCombinatorialFeasible 2 1 2 F D assign ∧
      (1 : Fin 2) ∈ facilitiesInRect coordsJ (boundingRect coordsI (zoneOf D assign 0) hZ0) ∧
      (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 1) <
        (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 0) ∧
      zoneOf D assign 1 = ∅ ∧
      ¬ (zoneOf D assign 1).sup (fun i ↦ (c i 1 : WithBot ℝ)) <
        (zoneOf D assign 1).sup (fun i ↦ (c i 0 : WithBot ℝ)) := by
  intro c coordsI coordsJ F D assign hZ0
  have hComb : IsCombinatorialFeasible 2 1 2 F D assign := by
    rw [isCombinatorialFeasible_iff_decidable]
    refine ⟨by simp [F], by simp [D], fun i _ ↦ by simp [F, assign], fun j _ ↦ ?_⟩
    simpa [D, assign] using Finset.card_filter_le D (fun i ↦ assign i = j)
  have hrect : (1 : Fin 2) ∈ facilitiesInRect coordsJ
      (boundingRect coordsI (zoneOf D assign 0) hZ0) := by
    rw [mem_facilitiesInRect_iff]
    exact mem_boundingRect_of_pair coordsI hZ0 (i₀ := 0) (i₁ := 1)
      (by simp [zoneOf, D, assign]) (by simp [zoneOf, D, assign])
      (by norm_num [coordsI, coordsJ]) (by norm_num [coordsI, coordsJ])
  have hlt : (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 1) <
      (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 0) := by
    rw [sup'_const_eq hZ0 _ 0 fun _ _ ↦ by simp [c], sup'_const_eq hZ0 _ 1 fun _ _ ↦ by simp [c]]
    norm_num
  have hZ1 : zoneOf D assign 1 = ∅ := by ext i; simp [zoneOf, D, assign]
  exact ⟨hComb, hrect, hlt, hZ1, by rw [hZ1]; simp⟩

/-- Counterexample (b) to literal Algorithm 4 (`main.tex` lines 357–359): even with `Z_j` fixed in
line 359, searching `J(R_j) \ F_bar` without excluding unprocessed facilities in `F` allows `k = 2`
(`F = {0, 1}`) to pick `j' = 1` during zone `0`, leave `J(R_1) \ {1} = {0}` nonempty, fail to
improve zone `1`, and output `F_bar = {1}` with `|F_bar| = 1 < 2`. -/
theorem alg4Literal_card_drop_witness :
    let c : Fin 4 → Fin 2 → ℝ := fun _ j ↦ if j = 0 then 10 else 1
    let coordsI : Fin 4 → ℝ × ℝ := ![(0, 0), (3, 2), (1, 0), (2, 2)]
    let coordsJ : Fin 2 → ℝ × ℝ := ![(1, 1), (2, 1)]
    let F : Finset (Fin 2) := {0, 1}
    let D : Finset (Fin 4) := Finset.univ
    let assign : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
    have hZ0 : (zoneOf D assign 0).Nonempty := ⟨0, by simp [zoneOf, D, assign]⟩
    have hZ1 : (zoneOf D assign 1).Nonempty := ⟨2, by simp [zoneOf, D, assign]⟩
    let J0 := facilitiesInRect coordsJ (boundingRect coordsI (zoneOf D assign 0) hZ0)
    let J1 := facilitiesInRect coordsJ (boundingRect coordsI (zoneOf D assign 1) hZ1)
    IsCombinatorialFeasible 4 2 2 F D assign ∧
      (1 : Fin 2) ∈ J0 \ ∅ ∧
      (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 1) <
        (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 0) ∧
      (J1 \ ({1} : Finset (Fin 2))).Nonempty ∧
      ¬ (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 0) <
        (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 1) ∧
      (({1} : Finset (Fin 2)) ∪ {1}).card < 2 := by
  intro c coordsI coordsJ F D assign hZ0 hZ1 J0 J1
  have hComb : IsCombinatorialFeasible 4 2 2 F D assign := by
    rw [isCombinatorialFeasible_iff_decidable]
    refine ⟨by decide, by decide, fun i _ ↦ ?_, fun j _ ↦ ?_⟩
    · dsimp [assign]; split_ifs <;> simp [F]
    · fin_cases j <;> decide
  have hJ0_1 : (1 : Fin 2) ∈ J0 := by
    rw [mem_facilitiesInRect_iff]
    exact mem_boundingRect_of_pair coordsI hZ0 (i₀ := 0) (i₁ := 1)
      (by simp [zoneOf, D, assign]) (by simp [zoneOf, D, assign])
      (by norm_num [coordsI, coordsJ]) (by norm_num [coordsI, coordsJ])
  have hJ1_0 : (0 : Fin 2) ∈ J1 := by
    rw [mem_facilitiesInRect_iff]
    exact mem_boundingRect_of_pair coordsI hZ1 (i₀ := 2) (i₁ := 3)
      (by simp [zoneOf, D, assign]) (by simp [zoneOf, D, assign])
      (by norm_num [coordsI, coordsJ]) (by norm_num [coordsI, coordsJ])
  have hlt0 : (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 1) <
      (zoneOf D assign 0).sup' hZ0 (fun i ↦ c i 0) := by
    rw [sup'_const_eq hZ0 _ 1 fun _ _ ↦ by simp [c], sup'_const_eq hZ0 _ 10 fun _ _ ↦ by simp [c]]
    norm_num
  have hnot1 : ¬ (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 0) <
      (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 1) := by
    rw [sup'_const_eq hZ1 _ 10 fun _ _ ↦ by simp [c], sup'_const_eq hZ1 _ 1 fun _ _ ↦ by simp [c]]
    norm_num
  exact ⟨hComb, Finset.mem_sdiff.mpr ⟨hJ0_1, by simp⟩, hlt0,
    ⟨0, Finset.mem_sdiff.mpr ⟨hJ1_0, by simp⟩⟩, hnot1, by norm_num⟩

/-- Counterexample (c) to literal Algorithm 4 (`main.tex` lines 356–359): without excluding `D` in
the non-colocated setting, searching `J(R_j) \ F_bar` picks `j' = 0 ∈ Z_1 ⊆ D` where
`c 0 0 = 0 < 1 = c 0 1`, violating `Disjoint D F_bar`. -/
theorem alg4Literal_colocation_witness :
    let c : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let coords : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 0)]
    let F : Finset (Fin 2) := {1}
    let D : Finset (Fin 2) := {0}
    let assign : Fin 2 → Fin 2 := fun _ ↦ 1
    have hZ1 : (zoneOf D assign 1).Nonempty := ⟨0, by simp [zoneOf, D, assign]⟩
    IsCombinatorialFeasible 1 1 1 F D assign ∧ Disjoint D F ∧
      (0 : Fin 2) ∈ facilitiesInRect coords (boundingRect coords (zoneOf D assign 1) hZ1) \ ∅ ∧
      (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 0) <
        (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 1) ∧
      ¬ Disjoint D ({0} : Finset (Fin 2)) := by
  intro c coords F D assign hZ1
  have hComb : IsCombinatorialFeasible 1 1 1 F D assign := by
    rw [isCombinatorialFeasible_iff_decidable]
    refine ⟨by simp [F], by simp [D], fun i _ ↦ by simp [F, assign], fun j _ ↦ ?_⟩
    simpa [D, assign] using Finset.card_filter_le D (fun i ↦ assign i = j)
  have hZ1_eq : zoneOf D assign 1 = {0} := by ext i; simp [zoneOf, D, assign]
  have hrect : (0 : Fin 2) ∈ facilitiesInRect coords
      (boundingRect coords (zoneOf D assign 1) hZ1) \ ∅ := by
    rw [Finset.sdiff_empty, mem_facilitiesInRect_iff]
    exact coords_mem_boundingRect coords hZ1 (by simp [zoneOf, D, assign])
  have hlt : (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 0) <
      (zoneOf D assign 1).sup' hZ1 (fun i ↦ c i 1) := by
    rw [sup'_const_eq hZ1 _ 0 fun i hi ↦ by
        rw [hZ1_eq, Finset.mem_singleton] at hi; subst hi; simp [c],
      sup'_const_eq hZ1 _ 1 fun i hi ↦ by
        rw [hZ1_eq, Finset.mem_singleton] at hi; subst hi; simp [c]]
    norm_num
  exact ⟨hComb, by simp [D, F], hrect, hlt, by simp [D]⟩

end LiteralAlgorithm4Witnesses

end Papers.arxiv_2211_12587
