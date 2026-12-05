module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor V. Fomin, Petr A. Golovach, Tanmay
   Inamdar, Nidhi Purohit, Saket Saurabh, "Exact Exponential Algorithms for Clustering
   Problems", arXiv:2208.06847, https://arxiv.org/abs/2208.06847. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06847.Defs
public import Papers.arxiv_2208_06847.SubsetConvMath
public import Papers.arxiv_2208_06847.StreamingButterfly
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional DP & Optimal Reconstruction for `$k$-median` / `$k$-means Facility Location`

Defines the executable streaming subset-convolution DP (`buildCost1Table`, `convStage`,
`tmFacilityDecide`), the distance-squaring reduction (`squareFacilityInstance`), and the explicit
optimal clustering backtracking routine (`reconstructFacilityClustering`) for Section 6 of
`arXiv:2208.06847` (`main.tex:1079-1102`), proving exact mathematical correctness
(`reconstructFacilityClustering_spec`, `tmFacilityDecide_eq_true_iff`). Multi-tape Turing-machine
time bounds and Theorem 4 live in `SubsetConvFacility.lean`.

## Main definitions

* `Papers.arxiv_2208_06847.reconstructFacilityClustering`: explicit optimal clustering recovery.
* `Papers.arxiv_2208_06847.tmFacilityDecide`: streaming subset-convolution DP decider.
* `Papers.arxiv_2208_06847.squareFacilityInstance`: distance-squaring reduction for `$k$-means`.

## Main results

* `Papers.arxiv_2208_06847.reconstructFacilityClustering_spec`
* `Papers.arxiv_2208_06847.tmFacilityDecide_eq_true_iff`
* `Papers.arxiv_2208_06847.buildAccStep_invariant`
* `Papers.arxiv_2208_06847.convStage_eq`
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib Cslib.Algorithms.Lean Cslib.BitString Turing.MultiTapeTM

/-! ### Part 1: Optimal Clustering Reconstruction (`main.tex:1097`) -/

private def bestFacility {n m : ℕ} (d : Fin n → Fin m → ℕ) (Y : Finset (Fin n)) (hm : 0 < m) :
    Fin m :=
  (List.finRange m).foldl
    (fun best f ↦ if (∑ x ∈ Y, d x f) < ∑ x ∈ Y, d x best then f else best) ⟨0, hm⟩

private theorem bestFacility_le {n m : ℕ} (d : Fin n → Fin m → ℕ) (Y : Finset (Fin n))
    (hm : 0 < m) (f : Fin m) :
    ∑ x ∈ Y, d x (bestFacility d Y hm) ≤ ∑ x ∈ Y, d x f := by
  have hfold : ∀ (l : List (Fin m)) (acc : Fin m),
      (∑ x ∈ Y, d x (l.foldl
        (fun best g ↦ if (∑ x ∈ Y, d x g) < ∑ x ∈ Y, d x best then g else best) acc) ≤
          ∑ x ∈ Y, d x acc) ∧
      ∀ g ∈ l, ∑ x ∈ Y, d x (l.foldl
        (fun best h ↦ if (∑ x ∈ Y, d x h) < ∑ x ∈ Y, d x best then h else best) acc) ≤
          ∑ x ∈ Y, d x g := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons a l ih =>
      intro acc
      simp only [List.foldl_cons]
      set acc' := if (∑ x ∈ Y, d x a) < ∑ x ∈ Y, d x acc then a else acc
      obtain ⟨h1, h2⟩ := ih acc'
      have ha_le : ∑ x ∈ Y, d x acc' ≤ ∑ x ∈ Y, d x a := by dsimp only [acc']; split_ifs <;> omega
      have hacc_le : ∑ x ∈ Y, d x acc' ≤ ∑ x ∈ Y, d x acc := by
        dsimp only [acc']; split_ifs <;> omega
      refine ⟨h1.trans hacc_le, fun g hg ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h1.trans ha_le
      · exact h2 g hg
  exact (hfold (List.finRange m) ⟨0, hm⟩).2 f (List.mem_finRange f)

private def combineFacilityClustering {n m i : ℕ} {Y A : Finset (Fin n)} (_hAY : A ⊆ Y)
    (clA : FacilityClustering {x : Fin n // x ∈ A} (Fin m) i)
    (clB : FacilityClustering {x : Fin n // x ∈ Y \ A} (Fin m) 1) :
    FacilityClustering {x : Fin n // x ∈ Y} (Fin m) (i + 1) where
  centers := clA.centers ∪ clB.centers
  card_centers_le :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add clA.card_centers_le clB.card_centers_le)
  assign := fun x ↦
    if hx : x.1 ∈ A then clA.assign ⟨x.1, hx⟩
    else clB.assign ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
  assign_mem := fun x ↦ by
    by_cases hx : x.1 ∈ A
    · simp only [hx, ↓reduceDIte]; exact Finset.mem_union_left _ (clA.assign_mem ⟨x.1, hx⟩)
    · simp only [hx, ↓reduceDIte]
      exact Finset.mem_union_right _ (clB.assign_mem ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩)

private theorem cost_combineFacilityClustering {n m i : ℕ} (d : Fin n → Fin m → ℕ)
    {Y A : Finset (Fin n)} (hAY : A ⊆ Y)
    (clA : FacilityClustering {x : Fin n // x ∈ A} (Fin m) i)
    (clB : FacilityClustering {x : Fin n // x ∈ Y \ A} (Fin m) 1) :
    (combineFacilityClustering hAY clA clB).cost (fun x f ↦ d x.1 f) =
      clA.cost (fun x f ↦ d x.1 f) + clB.cost (fun x f ↦ d x.1 f) := by
  rw [FacilityClustering.cost_eq_sum, FacilityClustering.cost_eq_sum,
    FacilityClustering.cost_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : {x : Fin n // x ∈ Y} ↦ x.1 ∈ A)]
  congr 1
  · refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun a : {x : Fin n // x ∈ A} ↦ a.1) h)
    · intro b _; exact ⟨⟨b.1, hAY b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
    · intro x hx; have hxA : x.1 ∈ A := (Finset.mem_filter.mp hx).2
      simp [combineFacilityClustering, hxA]
  · refine Finset.sum_bij
      (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun a : {x : Fin n // x ∈ Y \ A} ↦ a.1) h)
    · intro b _
      have hb := Finset.mem_sdiff.mp b.2
      exact ⟨⟨b.1, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
    · intro x hx; have hxA : x.1 ∉ A := (Finset.mem_filter.mp hx).2
      simp [combineFacilityClustering, hxA]

private def optBetterCl {X F : Type*} [Fintype X] [DecidableEq F] {k : ℕ} (d : X → F → ℕ)
    (a b : Option (FacilityClustering X F k)) : Option (FacilityClustering X F k) :=
  match a, b with
  | none, b => b
  | some c, none => some c
  | some c₁, some c₂ => if c₂.cost d < c₁.cost d then some c₂ else some c₁

private def reconstructFacilitySub {n m : ℕ} (d : Fin n → Fin m → ℕ) :
    (i : ℕ) → (Y : Finset (Fin n)) → Option (FacilityClustering {x : Fin n // x ∈ Y} (Fin m) i)
  | 0, Y =>
    if hY : Y = ∅ then
      some ⟨∅, Nat.zero_le _,
        fun x ↦ False.elim (by subst hY; exact Finset.notMem_empty x.1 x.2),
        fun x ↦ False.elim (by subst hY; exact Finset.notMem_empty x.1 x.2)⟩
    else none
  | 1, Y =>
    if hm : 0 < m then
      let f₀ := bestFacility d Y hm
      some ⟨{f₀}, by simp, fun _ ↦ f₀, fun _ ↦ Finset.mem_singleton_self f₀⟩
    else if hY : Y = ∅ then
      some ⟨∅, Nat.zero_le _,
        fun x ↦ False.elim (by subst hY; exact Finset.notMem_empty x.1 x.2),
        fun x ↦ False.elim (by subst hY; exact Finset.notMem_empty x.1 x.2)⟩
    else none
  | i + 2, Y =>
    (List.finRange (2 ^ n)).foldl (fun best (mask : Fin (2 ^ n)) ↦
      let A := Yates.maskSet n mask
      if hAY : A ⊆ Y then
        match reconstructFacilitySub d (i + 1) A, reconstructFacilitySub d 1 (Y \ A) with
        | some clA, some clB =>
          optBetterCl (fun x f ↦ d x.1 f) best (some (combineFacilityClustering hAY clA clB))
        | _, _ => best
      else best) none

private theorem reconstructFacilitySub_one_spec {n m : ℕ} (d : Fin n → Fin m → ℕ)
    (Y : Finset (Fin n)) :
    (reconstructFacilitySub d 1 Y = none ↔ facilityOptCost d 1 Y = ⊤) ∧
      ∀ cl, reconstructFacilitySub d 1 Y = some cl →
        ((cl.cost (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) = facilityOptCost d 1 Y := by
  unfold reconstructFacilitySub
  by_cases hm : 0 < m
  · simp only [hm, ↓reduceDIte]
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [facilityOptCost_one]
    refine ⟨?_, fun cl hcl ↦ ?_⟩
    · by_cases hY : Y = ∅
      · simp [hY]
      · have hne : (⨅ f : Fin m, ((∑ x ∈ Y, d x f : ℕ) : WithTop ℕ)) ≠ ⊤ :=
          ne_top_of_le_ne_top WithTop.coe_ne_top (iInf_le _ ⟨0, hm⟩)
        simp [hY]
    · obtain rfl := Option.some.inj hcl
      have hcost : ∑ x : {x : Fin n // x ∈ Y}, d x.1 (bestFacility d Y hm) =
          ∑ x ∈ Y, d x (bestFacility d Y hm) :=
        Finset.sum_coe_sort Y (fun x ↦ d x (bestFacility d Y hm))
      rw [FacilityClustering.cost_eq_sum]
      rw [hcost]
      by_cases hY : Y = ∅
      · subst hY; simp
      · simp only [hY, ↓reduceIte]
        refine le_antisymm ?_ (iInf_le _ (bestFacility d Y hm))
        rw [le_iInf_iff]
        exact fun f ↦ WithTop.coe_le_coe.mpr (bestFacility_le d Y hm f)
  · simp only [hm, ↓reduceDIte]
    split_ifs with hY
    · subst hY
      refine ⟨?_, fun cl hcl ↦ ?_⟩
      · have h0 : facilityOptCost d 1 (∅ : Finset (Fin n)) = 0 := by
          refine le_antisymm ?_ (by simp)
          let cl0 : FacilityClustering {x : Fin n // x ∈ (∅ : Finset (Fin n))} (Fin m) 1 :=
            ⟨∅, Nat.zero_le _, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
              fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
          have : IsEmpty {x : Fin n // x ∈ (∅ : Finset (Fin n))} :=
            ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
          exact (facilityOptCost_le d cl0).trans (by simp [FacilityClustering.cost_eq_sum])
        simp [h0]
      · obtain rfl := Option.some.inj hcl
        refine le_antisymm ?_ (facilityOptCost_le d _)
        have : IsEmpty {x : Fin n // x ∈ (∅ : Finset (Fin n))} :=
          ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
        simp [FacilityClustering.cost_eq_sum]
    · have hne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY
      have htop : facilityOptCost d 1 Y = ⊤ := by
        rw [eq_top_iff, le_facilityOptCost_iff]
        intro cl
        obtain ⟨y, hy⟩ := hne
        exact False.elim (by have := (cl.assign ⟨y, hy⟩).isLt; omega)
      simp [htop]

private theorem reconstructFacilitySub_spec {n m : ℕ} (d : Fin n → Fin m → ℕ) (i : ℕ)
    (Y : Finset (Fin n)) :
    (reconstructFacilitySub d i Y = none ↔ facilityOptCost d i Y = ⊤) ∧
      ∀ cl, reconstructFacilitySub d i Y = some cl →
        ((cl.cost (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) = facilityOptCost d i Y := by
  induction i generalizing Y with
  | zero =>
    unfold reconstructFacilitySub
    rw [facilityOptCost_zero]
    split_ifs with hY
    · subst hY
      refine ⟨by simp, fun cl hcl ↦ ?_⟩
      obtain rfl := Option.some.inj hcl
      have : IsEmpty {x : Fin n // x ∈ (∅ : Finset (Fin n))} :=
        ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      simp [FacilityClustering.cost_eq_sum]
    · simp
  | succ i ih =>
    cases i with
    | zero => exact reconstructFacilitySub_one_spec d Y
    | succ i =>
      set stepFn : Option (FacilityClustering {x : Fin n // x ∈ Y} (Fin m) (i + 2)) →
          Fin (2 ^ n) → Option (FacilityClustering {x : Fin n // x ∈ Y} (Fin m) (i + 2)) :=
        fun best mask ↦
          let A := Yates.maskSet n mask
          if hAY : A ⊆ Y then
            match reconstructFacilitySub d (i + 1) A, reconstructFacilitySub d 1 (Y \ A) with
            | some clA, some clB =>
              optBetterCl (fun x f ↦ d x.1 f) best (some (combineFacilityClustering hAY clA clB))
            | _, _ => best
          else best
      let valOpt (o : Option (FacilityClustering {x : Fin n // x ∈ Y} (Fin m) (i + 2))) :
          WithTop ℕ :=
        match o with | none => ⊤ | some cl => (cl.cost (fun x f ↦ d x.1 f) : ℕ)
      have hbetter : ∀ a b, valOpt (optBetterCl (fun x f ↦ d x.1 f) a b) =
          min (valOpt a) (valOpt b) := by
        intro a b
        cases a with
        | none => cases b <;> simp [optBetterCl, valOpt]
        | some c₁ =>
          cases b with
          | none => simp [optBetterCl, valOpt]
          | some c₂ =>
            dsimp only [optBetterCl, valOpt]
            split_ifs with hlt
            · exact (min_eq_right (WithTop.coe_le_coe.mpr (le_of_lt hlt))).symm
            · exact (min_eq_left (WithTop.coe_le_coe.mpr (Nat.le_of_not_lt hlt))).symm
      have hstep : ∀ best mask, valOpt (stepFn best mask) =
          if Yates.maskSet n mask ⊆ Y then
            min (valOpt best)
              (facilityOptCost d (i + 1) (Yates.maskSet n mask) +
                facilityOptCost d 1 (Y \ Yates.maskSet n mask))
          else valOpt best := by
        intro best mask
        dsimp only [stepFn]
        split_ifs with hAY
        · have ihA := ih (Yates.maskSet n mask)
          have ihB := reconstructFacilitySub_one_spec d (Y \ Yates.maskSet n mask)
          cases hA : reconstructFacilitySub d (i + 1) (Yates.maskSet n mask) with
          | none => rw [ihA.1.mp hA, WithTop.top_add, min_top_right]
          | some clA =>
            cases hB : reconstructFacilitySub d 1 (Y \ Yates.maskSet n mask) with
            | none => rw [ihB.1.mp hB, WithTop.add_top, min_top_right]
            | some clB =>
              rw [hbetter]; congr 1; dsimp only [valOpt]
              rw [cost_combineFacilityClustering, ← ihA.2 clA hA, ← ihB.2 clB hB]; rfl
        · rfl
      have hfold : ∀ (l : List (Fin (2 ^ n))) (init : _),
          valOpt (l.foldl stepFn init) =
            min (valOpt init) (⨅ mask ∈ l, if Yates.maskSet n mask ⊆ Y then
              facilityOptCost d (i + 1) (Yates.maskSet n mask) +
                facilityOptCost d 1 (Y \ Yates.maskSet n mask) else ⊤) := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons a l ih_l =>
          intro init
          simp only [List.foldl_cons, ih_l, hstep]
          rw [show (⨅ mask ∈ a :: l, if Yates.maskSet n mask ⊆ Y then
              facilityOptCost d (i + 1) (Yates.maskSet n mask) +
                facilityOptCost d 1 (Y \ Yates.maskSet n mask) else ⊤) =
              min (if Yates.maskSet n a ⊆ Y then
                facilityOptCost d (i + 1) (Yates.maskSet n a) +
                  facilityOptCost d 1 (Y \ Yates.maskSet n a) else ⊤)
                (⨅ mask ∈ l, if Yates.maskSet n mask ⊆ Y then
                  facilityOptCost d (i + 1) (Yates.maskSet n mask) +
                    facilityOptCost d 1 (Y \ Yates.maskSet n mask) else ⊤) by
            refine le_antisymm ?_ ?_
            · exact le_min (iInf₂_le a List.mem_cons_self)
                (le_iInf₂ fun m hm ↦ iInf₂_le m (List.mem_cons_of_mem _ hm))
            · refine le_iInf₂ fun m hm ↦ ?_
              rcases List.mem_cons.mp hm with rfl | hm
              · exact min_le_left _ _
              · exact (min_le_right _ _).trans (iInf₂_le m hm)]
          split_ifs <;> simp [min_assoc]
      have hval : valOpt (reconstructFacilitySub d (i + 2) Y) = facilityOptCost d (i + 2) Y := by
        have hunf : reconstructFacilitySub d (i + 2) Y =
            (List.finRange (2 ^ n)).foldl stepFn none := by
          unfold reconstructFacilitySub
          congr 1
          funext best mask
          dsimp only [stepFn]
          by_cases hAY : Yates.maskSet n mask ⊆ Y
          · simp only [hAY, ↓reduceDIte]
            cases reconstructFacilitySub d (i + 1) (Yates.maskSet n mask) <;>
              cases reconstructFacilitySub d 1 (Y \ Yates.maskSet n mask) <;> rfl
          · simp only [hAY, ↓reduceDIte]
        rw [hunf, hfold, show valOpt none = ⊤ from rfl, min_top_left, obs_fl_dp]
        refine le_antisymm ?_ ?_
        · rw [le_minSumConv_iff]
          intro A hAY
          exact (iInf₂_le (Yates.maskIndex A) (List.mem_finRange _)).trans (by simp [hAY])
        · rw [le_iInf₂_iff]
          intro mask _
          split_ifs with hAY
          · exact minSumConv_le _ _ hAY
          · exact le_top
      cases hres : reconstructFacilitySub d (i + 2) Y with
      | none =>
        rw [hres] at hval; dsimp only [valOpt] at hval; simp [hval.symm]
      | some cl =>
        rw [hres] at hval
        refine ⟨?_, fun cl' hcl' ↦ Option.some.inj hcl' ▸ hval⟩
        have hne : facilityOptCost d (i + 2) Y ≠ ⊤ := by rw [← hval]; exact WithTop.coe_ne_top
        simp [hne]

/-- **Optimal clustering reconstruction (`main.tex:1097`)**: computes an explicit optimal
`FacilityClustering (Fin n) (Fin m) k` achieving `facilityOptCost d k Finset.univ` whenever a
feasible clustering exists. -/
def reconstructFacilityClustering {n m : ℕ} (d : Fin n → Fin m → ℕ) (k : ℕ) :
    Option (FacilityClustering (Fin n) (Fin m) k) :=
  (reconstructFacilitySub d (min k n) Finset.univ).map fun cl ↦
    ⟨cl.centers, cl.card_centers_le.trans (min_le_left k n),
      fun x ↦ cl.assign ⟨x, Finset.mem_univ x⟩,
      fun x ↦ cl.assign_mem ⟨x, Finset.mem_univ x⟩⟩

/-- **Correctness of `reconstructFacilityClustering` (`main.tex:1097`)**: returns `none` iff
`facilityOptCost d k Finset.univ = ⊤`, and otherwise returns an explicit optimal clustering whose
cost equals `facilityOptCost d k Finset.univ`. -/
theorem reconstructFacilityClustering_spec {n m : ℕ} (d : Fin n → Fin m → ℕ) (k : ℕ) :
    (reconstructFacilityClustering d k = none ↔ facilityOptCost d k Finset.univ = ⊤) ∧
      ∀ cl, reconstructFacilityClustering d k = some cl →
        ((cl.cost d : ℕ) : WithTop ℕ) = facilityOptCost d k Finset.univ := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hmin : facilityOptCost d k Finset.univ = facilityOptCost d (min k n) Finset.univ := by
    rw [facilityOptCost_eq_min_card, hcard]
  obtain ⟨hnone, hsome⟩ := reconstructFacilitySub_spec d (min k n) Finset.univ
  unfold reconstructFacilityClustering
  rw [hmin]
  cases h : reconstructFacilitySub d (min k n) Finset.univ with
  | none => simp [hnone.mp h]
  | some cl0 =>
    refine ⟨?_, fun cl hcl ↦ ?_⟩
    · have hne : facilityOptCost d (min k n) Finset.univ ≠ ⊤ := by
        rw [← hsome cl0 h]; exact WithTop.coe_ne_top
      simp [hne]
    · simp only [Option.map_some, Option.some.injEq] at hcl; subst hcl
      have hcost : ∑ x : Fin n, d x (cl0.assign ⟨x, Finset.mem_univ x⟩) =
          cl0.cost (fun x f ↦ d x.1 f) :=
        (Finset.sum_coe_sort Finset.univ (fun x ↦ d x (cl0.assign ⟨x, Finset.mem_univ x⟩))).symm
      change ((∑ x : Fin n, d x (cl0.assign ⟨x, Finset.mem_univ x⟩) : ℕ) : WithTop ℕ) = _
      rw [hcost]; exact hsome cl0 h

/-! ### Part 2: Streaming Subset-Convolution DP Definitions & Mathematical Correctness -/

/-- One subset entry in the streaming DP table: `(popcount, f(S), cost_1(S))`. -/
abbrev DPCell := ℕ × Option ℕ × Option ℕ

/-- Binary/unary encoding of `DPCell`. -/
abbrev encDPCell : DPCell ↪ List Bool :=
  encPair encUnary (encPair (encOption encNat) (encOption encNat))

/-- Encoded bit-length formula for `encDPCell`. -/
theorem length_encDPCell (c : DPCell) :
    (encDPCell c).length =
      2 * c.1 + 1 + (2 * (encOption encNat c.2.1).length + 1 +
        (encOption encNat c.2.2).length) := by
  simp only [encDPCell, length_encPair, encUnary_apply, List.length_replicate]

/-- Ranked truncated polynomial grid `(n + 1) × (M + 1)` over `ℤ`. -/
abbrev PolyGrid := List (List ℤ)

/-- Framed binary-integer encoding of `PolyGrid`. -/
abbrev encPolyGrid : PolyGrid ↪ List Bool := encList (encList encIntBin)

/-- Cell during ranked Zeta passes: metadata `(popcount, cost_1(S))` plus two `PolyGrid`s. -/
abbrev ZetaCell := (ℕ × Option ℕ) × (PolyGrid × PolyGrid)

/-- Encoding of `ZetaCell`. -/
abbrev encZetaCell : ZetaCell ↪ List Bool :=
  encPair (encPair encUnary (encOption encNat)) (encPair encPolyGrid encPolyGrid)

/-- Encoded bit-length formula for `encZetaCell`. -/
theorem length_encZetaCell (c : ZetaCell) :
    (encZetaCell c).length =
      2 * (encPair encUnary (encOption encNat) c.1).length + 1 +
        (2 * (encPolyGrid c.2.1).length + 1 + (encPolyGrid c.2.2).length) := by
  rw [encZetaCell, length_encPair, length_encPair (enc₁ := encPolyGrid)]

/-- Cell during ranked Möbius passes: metadata `(popcount, cost_1(S))` plus product `PolyGrid`. -/
abbrev MobiusCell := (ℕ × Option ℕ) × PolyGrid

/-- Encoding of `MobiusCell`. -/
abbrev encMobiusCell : MobiusCell ↪ List Bool :=
  encPair (encPair encUnary (encOption encNat)) encPolyGrid

/-- Encoded bit-length formula for `encMobiusCell`. -/
theorem length_encMobiusCell (c : MobiusCell) :
    (encMobiusCell c).length =
      2 * (encPair encUnary (encOption encNat) c.1).length + 1 + (encPolyGrid c.2).length := by
  rw [encMobiusCell, length_encPair]

/-- Accumulator cell during the `n` doubling passes building `cost_1`. -/
abbrev AccCell := ℕ × List ℕ

/-- Encoding of `AccCell`. -/
abbrev encAccCell : AccCell ↪ List Bool := encPair encUnary (encList encNat)

/-- Encoded bit-length formula for `encAccCell`. -/
theorem length_encAccCell (c : AccCell) :
    (encAccCell c).length = 2 * c.1 + 1 + (encList encNat c.2).length := by
  rw [encAccCell, length_encPair, encUnary_apply, List.length_replicate]

/-- Minimum of a list of natural numbers (`none` on `[]`). -/
@[expose] def minNatList (l : List ℕ) : Option ℕ :=
  match l with | [] => none | a :: rest => some (rest.foldl min a)

/-- `minNatList` returns `none` on the empty list. -/
theorem minNatList_nil : minNatList [] = none := rfl

/-- `minNatList` on a nonempty list folds `min` from the head. -/
theorem minNatList_cons (a : ℕ) (rest : List ℕ) :
    minNatList (a :: rest) = some (rest.foldl min a) := rfl

private theorem minNatList_eq_some_iff {l : List ℕ} {v : ℕ} (hl : l ≠ []) :
    minNatList l = some v ↔ v ∈ l ∧ ∀ w ∈ l, v ≤ w := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a rest =>
    have hfold : ∀ (xs : List ℕ) (acc : ℕ),
        (xs.foldl min acc = acc ∨ xs.foldl min acc ∈ xs) ∧
        xs.foldl min acc ≤ acc ∧ ∀ w ∈ xs, xs.foldl min acc ≤ w := by
      intro xs
      induction xs with
      | nil => intro acc; exact ⟨Or.inl rfl, le_rfl, fun _ h ↦ by simp at h⟩
      | cons b xs ih =>
        intro acc
        simp only [List.foldl_cons]
        obtain ⟨hmem, h1, h2⟩ := ih (min acc b)
        refine ⟨?_, h1.trans (min_le_left _ _), fun w hw ↦ ?_⟩
        · rcases hmem with heq | hm
          · rw [heq]; rcases min_cases acc b with ⟨hm, _⟩ | ⟨hm, _⟩
            · exact Or.inl hm
            · exact Or.inr (by rw [hm]; exact List.mem_cons_self)
          · exact Or.inr (List.mem_cons_of_mem _ hm)
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact h1.trans (min_le_right _ _)
          · exact h2 w hw
    obtain ⟨hmem, hle_a, hle_rest⟩ := hfold rest a
    simp only [minNatList, Option.some.injEq]
    constructor
    · rintro rfl
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rcases hmem with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ h
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hle_a
        · exact hle_rest w hw
    · rintro ⟨hv, hmin⟩
      refine le_antisymm ?_ ?_
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact hle_a
        · exact hle_rest v hv
      · rcases hmem with h | h
        · exact hmin a List.mem_cons_self |>.trans_eq h.symm
        · exact hmin _ (List.mem_cons_of_mem _ h)

/-- Row of distances from client `j` to facilities `0 .. m - 1`. -/
@[expose] def facRowOf (D : List (List ℕ)) (n m j : ℕ) : List ℕ :=
  (List.range m).map fun f ↦ matDist D j (n + f)

/-- Length of `facRowOf D n m j` equals `m`. -/
theorem length_facRowOf (D : List (List ℕ)) (n m j : ℕ) :
    (facRowOf D n m j).length = m := by
  simp [facRowOf]

/-- Membership characterization for `facRowOf`. -/
theorem mem_facRowOf_iff {D : List (List ℕ)} {n m j v : ℕ} :
    v ∈ facRowOf D n m j ↔ ∃ f < m, matDist D j (n + f) = v := by
  simp [facRowOf]

/-- Update one accumulator cell by adding client `j`'s distance row. -/
@[expose] def addClientRow (facRow : List ℕ) (cell : AccCell) : AccCell :=
  (cell.1 + 1, (List.range cell.2.length).map fun f ↦ cell.2.getD f 0 + facRow.getD f 0)

/-- One doubling step building the `2 ^ n` table of facility-sum vectors. -/
@[expose] def buildAccStep (p : ((List (List ℕ) × ℕ × ℕ) × ℕ) × List AccCell) :
    ((List (List ℕ) × ℕ × ℕ) × ℕ) × List AccCell :=
  let row := facRowOf p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2
  ((p.1.1, p.1.2 + 1), p.2 ++ p.2.map fun cell ↦ addClientRow row cell)

/-- Build the initial `2 ^ n` table storing `(S.card, cost_1(S), cost_1(S))`. -/
@[expose] def buildCost1Table (D : List (List ℕ)) (n m : ℕ) : List DPCell :=
  let st0 : ((List (List ℕ) × ℕ × ℕ) × ℕ) × List AccCell :=
    (((D, n, m), 0), [(0, List.replicate m 0)])
  ((buildAccStep^[n] st0).2).map fun cell ↦
    let c := minNatList cell.2
    (cell.1, c, c)

/-- Embed one optional value at rank `pop` into an `(n + 1) × (M + 1)` polynomial grid. -/
@[expose] def embedOne (n M pop : ℕ) (val : Option ℕ) : PolyGrid :=
  (List.range (n + 1)).map fun r ↦
    if r = pop then
      match val with
      | none => List.replicate (M + 1) 0
      | some v => (List.range (M + 1)).map fun d ↦ if d = v then (1 : ℤ) else 0
    else List.replicate (M + 1) 0

/-- Embed one `DPCell` into a `ZetaCell`. -/
@[expose] def embedCell (p : (ℕ × ℕ) × DPCell) : ZetaCell :=
  ((p.2.1, p.2.2.2), (embedOne p.1.1 p.1.2 p.2.1 p.2.2.1, embedOne p.1.1 p.1.2 p.2.1 p.2.2.2))

/-- First projection of `embedCell`. -/
theorem embedCell_fst (p : (ℕ × ℕ) × DPCell) : (embedCell p).1 = (p.2.1, p.2.2.2) :=
  rfl

/-- Pointwise row addition over `ℤ`. -/
@[expose] def rowAdd (a b : List ℤ) : List ℤ :=
  (List.range a.length).map fun d ↦ a.getD d 0 + b.getD d 0

/-- Pointwise grid addition over `ℤ`. -/
@[expose] def gridAdd (A B : PolyGrid) : PolyGrid :=
  (List.range A.length).map fun r ↦ rowAdd (A.getD r []) (B.getD r [])

/-- Butterfly combine operation for forward ranked Zeta transform (preserves `o`'s metadata). -/
@[expose] def zetaCombine (e o : ZetaCell) : ZetaCell :=
  (o.1, (gridAdd e.2.1 o.2.1, gridAdd e.2.2 o.2.2))

/-- Pointwise ranked truncated polynomial multiplication on one `ZetaCell`. -/
@[expose] def mulCell (p : (ℕ × ℕ) × ZetaCell) : MobiusCell :=
  (p.2.1, (List.range (p.1.1 + 1)).map fun r ↦
    (List.range (p.1.2 + 1)).map fun d ↦
      ((List.range (r + 1)).map fun a ↦
        ((List.range (d + 1)).map fun t ↦
          (p.2.2.1.getD a []).getD t 0 * (p.2.2.2.getD (r - a) []).getD (d - t) 0).sum).sum)

/-- Pointwise row subtraction `b - a` over `ℤ`. -/
@[expose] def rowSub (b a : List ℤ) : List ℤ :=
  (List.range b.length).map fun d ↦ b.getD d 0 - a.getD d 0

/-- Pointwise grid subtraction `B - A` over `ℤ`. -/
@[expose] def gridSub (B A : PolyGrid) : PolyGrid :=
  (List.range B.length).map fun r ↦ rowSub (B.getD r []) (A.getD r [])

/-- Butterfly combine operation for inverse ranked Möbius transform (`o - e`). -/
@[expose] def mobiusCombine (e o : MobiusCell) : MobiusCell :=
  (o.1, gridSub o.2 e.2)

/-- Read out the smallest nonzero coefficient index in row `pop` of `H`. -/
@[expose] def readoutCell (p : ℕ × MobiusCell) : DPCell :=
  let row := p.2.2.getD p.2.1.1 []
  (p.2.1.1, (List.range (p.1 + 1)).find? fun d ↦ !(decide (row.getD d 0 = 0)), p.2.1.2)

/-- One complete ranked Zeta → pointwise Mul → Möbius min-sum subset-convolution DP stage. -/
@[expose] def convStage (p : (ℕ × ℕ) × List DPCell) : (ℕ × ℕ) × List DPCell :=
  let z0 := p.2.map fun c ↦ embedCell (p.1, c)
  let zN := (passStep zetaCombine)^[p.1.1] z0
  let m0 := zN.map fun c ↦ mulCell (p.1, c)
  let mN := (passStep mobiusCombine)^[p.1.1] m0
  (p.1, mN.map fun c ↦ readoutCell (p.1.2, c))

/-- First projection of `convStage`. -/
theorem convStage_fst (p : (ℕ × ℕ) × List DPCell) : (convStage p).1 = p.1 :=
  rfl

/-- Second projection of `convStage`. -/
theorem convStage_snd (p : (ℕ × ℕ) × List DPCell) :
    (convStage p).2 =
      ((passStep mobiusCombine)^[p.1.1]
        (((passStep zetaCombine)^[p.1.1]
          (p.2.map fun c ↦ embedCell (p.1, c))).map fun c ↦ mulCell (p.1, c))).map
            fun c ↦ readoutCell (p.1.2, c) :=
  rfl

/-- Coerce `Option ℕ` to `WithTop ℕ`. -/
@[expose] def optToWithTop : Option ℕ → WithTop ℕ
  | none => ⊤
  | some v => (v : WithTop ℕ)

/-- Compute `min B v` in unary when `B` is unary and `v` is binary. -/
@[expose] def boundedNatToUnary (B v : ℕ) : ℕ :=
  ((List.range B).filter fun i ↦ decide (i < v)).length

theorem boundedNatToUnary_eq_min (B v : ℕ) : boundedNatToUnary B v = min B v := by
  unfold boundedNatToUnary
  induction B with
  | zero => simp
  | succ B ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    simp only [List.filter_cons, List.filter_nil]
    split_ifs with h <;> simp at h ⊢ <;> omega

/-- Streaming subset-convolution exact decision procedure for `KMedianFacility` (`main.tex:1098`).
On valid instances with `n > 0` clients and `m > 0` facilities, builds the `2 ^ n` table of
`cost_1` values via `n` doubling passes and runs `min k n - 1` ranked Zeta–Mul–Möbius subset
convolution stages over `2 ^ n` subsets. -/
@[expose] def tmFacilityDecide (x : KMedianFacilityInstance) : Bool :=
  if decide (x.dist.length = x.numClients + x.numFacilities) && decide (1 ≤ x.k) then
    if decide (x.numClients = 0) then true
    else if decide (x.numFacilities = 0) then false
    else
      let n := boundedNatToUnary x.dist.length x.numClients
      let m := x.dist.length - n
      let k' := boundedNatToUnary n x.k
      let M := n * maxMatDist x.dist
      let tab1 := buildCost1Table x.dist n m
      let tabK := (convStage^[k' - 1] ((n, M), tab1)).2
      let lastCell := tabK.foldl (fun _ c ↦ c) (0, none, none)
      match lastCell.2.1 with
      | none => false
      | some c => decide (c ≤ x.bound)
  else false

/-- Distance-squaring transformation reducing `MetricKMeansFacility` to `KMedianFacility`
(`main.tex:1101`). -/
@[expose] def squareFacilityInstance (x : KMedianFacilityInstance) : KMedianFacilityInstance :=
  ⟨x.numClients, x.numFacilities, x.dist.map fun row ↦ row.map fun v ↦ v * v, x.k, x.bound⟩

/-- Client count is preserved by `squareFacilityInstance`. -/
theorem squareFacilityInstance_numClients (x : KMedianFacilityInstance) :
    (squareFacilityInstance x).numClients = x.numClients := rfl

/-- Facility count is preserved by `squareFacilityInstance`. -/
theorem squareFacilityInstance_numFacilities (x : KMedianFacilityInstance) :
    (squareFacilityInstance x).numFacilities = x.numFacilities := rfl

/-- Distance matrix of `squareFacilityInstance`. -/
theorem squareFacilityInstance_dist (x : KMedianFacilityInstance) :
    (squareFacilityInstance x).dist = x.dist.map fun row ↦ row.map fun v ↦ v * v := rfl

theorem buildAccStep_invariant (D : List (List ℕ)) (n m : ℕ) (j : ℕ) (hj : j ≤ n) :
    let st0 : ((List (List ℕ) × ℕ × ℕ) × ℕ) × List AccCell :=
      (((D, n, m), 0), [(0, List.replicate m 0)])
    (buildAccStep^[j] st0).1 = ((D, n, m), j) ∧
    (buildAccStep^[j] st0).2 = tabulateLSB j fun bs ↦
      ((setOfBits j bs).card,
        (List.range m).map fun f ↦ ∑ x ∈ setOfBits j bs, matDist D x.1 (n + f)) := by
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [Function.iterate_zero_apply, tabulateLSB_zero, List.cons.injEq, Prod.mk.injEq,
      and_true]
    exact ⟨by simp [setOfBits_nil], List.ext_getElem (by simp) fun _ _ _ ↦ by simp [setOfBits_nil]⟩
  | succ j ih =>
    dsimp only at ih ⊢
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply', buildAccStep]
    refine ⟨by simp [h1], ?_⟩
    rw [h1, h2, map_tabulateLSB, ← tabulateLSB_append_eq]
    have hset_false : ∀ bs : List Bool, bs.length = j →
        setOfBits (j + 1) (bs ++ [false]) =
          (setOfBits j bs).map ⟨Fin.castSucc, Fin.castSucc_injective j⟩ := by
      intro bs hbs
      ext x
      simp only [mem_setOfBits_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
      by_cases hx : x.1 < j
      · rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_append_left (by omega)]
        constructor
        · intro hb; refine ⟨⟨x.1, hx⟩, ?_, Fin.ext rfl⟩; rwa [List.getD_eq_getElem _ _ (by omega)]
        · rintro ⟨y, hy, rfl⟩; rwa [List.getD_eq_getElem _ _ (by omega)] at hy
      · have hxj : x.1 = j := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_append_right (by omega)]
        simp only [hbs, hxj, Nat.sub_self, List.getElem_cons_zero, Bool.false_eq_true, false_iff,
          not_exists, not_and]
        intro y _ heq; have := congrArg Fin.val heq; simp only [Fin.val_castSucc] at this; omega
    have hset_true : ∀ bs : List Bool, bs.length = j →
        setOfBits (j + 1) (bs ++ [true]) =
          insert ⟨j, Nat.lt_succ_self j⟩
            ((setOfBits j bs).map ⟨Fin.castSucc, Fin.castSucc_injective j⟩) := by
      intro bs hbs
      ext x
      simp only [mem_setOfBits_iff, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk, Fin.ext_iff]
      by_cases hx : x.1 < j
      · rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_append_left (by omega)]
        constructor
        · intro hb; right; refine ⟨⟨x.1, hx⟩, ?_, rfl⟩; rwa [List.getD_eq_getElem _ _ (by omega)]
        · rintro (hEq | ⟨y, hy, hEq⟩)
          · omega
          · simp only [Fin.val_castSucc] at hEq
            have hx_eq : x.1 = y.1 := hEq.symm
            rw [List.getD_eq_getElem _ _ (by omega)] at hy
            simpa only [hx_eq] using hy
      · have hxj : x.1 = j := by omega
        rw [List.getD_eq_getElem _ _ (by simp [hbs]; omega), List.getElem_append_right (by omega)]
        simp [hbs, hxj]
    refine congrArg₂ (· ++ ·) (tabulateLSB_congr fun bs hbs ↦ ?_)
      (tabulateLSB_congr fun bs hbs ↦ ?_)
    · rw [hset_false bs hbs, Finset.card_map]
      exact congrArg _ (List.ext_getElem (by simp) fun _ _ _ ↦ by simp [Finset.sum_map])
    · rw [hset_true bs hbs]
      have hnotmem : (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)) ∉
          (setOfBits j bs).map ⟨Fin.castSucc, Fin.castSucc_injective j⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castSucc]
        rintro ⟨y, _, hy⟩; omega
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map]
      simp only [addClientRow, Prod.mk.injEq, true_and]
      refine List.ext_getElem (by simp) fun f hf₁ hf₂ ↦ ?_
      have hf : f < m := by
        simp only [List.length_map, List.length_range] at hf₁
        exact hf₁
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      have hfac_get : (facRowOf D n m j).getD f 0 = matDist D j (n + f) := by
        unfold facRowOf
        rw [List.getD_eq_getElem _ _ (by simp [hf]), List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp [hf]), List.getElem_map, List.getElem_range, hfac_get,
        Finset.sum_insert hnotmem, Finset.sum_map, add_comm]
      rfl

theorem buildCost1Table_eq (D : List (List ℕ)) (n m : ℕ) :
    buildCost1Table D n m = tabulateLSB n fun bs ↦
      let S := setOfBits n bs
      let c := minNatList ((List.range m).map fun f ↦ ∑ x ∈ S, matDist D x.1 (n + f))
      (S.card, c, c) := by
  unfold buildCost1Table
  dsimp only
  rw [(buildAccStep_invariant D n m n le_rfl).2, map_tabulateLSB]

private theorem optToWithTop_minNatList_eq_cost1 (D : List (List ℕ)) (n m : ℕ) (hm : 0 < m)
    (S : Finset (Fin n)) :
    optToWithTop (minNatList ((List.range m).map fun f ↦ ∑ x ∈ S, matDist D x.1 (n + f))) =
      facilityOptCost (fun (i : Fin n) (j : Fin m) ↦ matDist D i.1 (n + j.1)) 1 S := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [facilityOptCost_one]
  set l := (List.range m).map fun f ↦ ∑ x ∈ S, matDist D x.1 (n + f)
  have hne : l ≠ [] := by intro h; have := congrArg List.length h; simp [l] at this; omega
  cases hmin : minNatList l with
  | none =>
    exfalso
    cases hl : l with
    | nil => exact hne hl
    | cons _ _ => rw [hl] at hmin; simp [minNatList] at hmin
  | some v =>
    obtain ⟨hv_mem, hv_le⟩ := (minNatList_eq_some_iff hne).mp hmin
    simp only [l, List.mem_map, List.mem_range] at hv_mem
    obtain ⟨f₀, hf₀_lt, hf₀_eq⟩ := hv_mem
    dsimp only [optToWithTop]
    by_cases hS : S = ∅
    · subst hS
      simp only [Finset.sum_empty] at hf₀_eq
      simp [← hf₀_eq]
    · simp only [hS, ↓reduceIte]
      refine le_antisymm ?_
        ((iInf_le (fun c : Fin m ↦ ((∑ x ∈ S, matDist D x.1 (n + c.1) : ℕ) : WithTop ℕ))
          ⟨f₀, hf₀_lt⟩).trans_eq (congrArg (fun a : ℕ ↦ (a : WithTop ℕ)) hf₀_eq))
      rw [le_iInf_iff]
      exact fun f ↦ WithTop.coe_le_coe.mpr
        (hv_le _ (List.mem_map.mpr ⟨f.1, List.mem_range.mpr f.isLt, rfl⟩))

/-- Shape invariant for an `(n + 1) × (M + 1)` polynomial grid. -/
@[expose] def GridShape (n M : ℕ) (G : PolyGrid) : Prop :=
  G.length = n + 1 ∧ ∀ r ∈ G, r.length = M + 1

/-- Shape and bit-size invariant for a `PolyGrid`. -/
@[expose] def GridBound (n M K : ℕ) (G : PolyGrid) : Prop :=
  GridShape n M G ∧ ∀ row ∈ G, ∀ z ∈ row, z.natAbs.size ≤ K

theorem gridBound_embedOne (n M pop : ℕ) (val : Option ℕ) :
    GridBound n M 1 (embedOne n M pop val) := by
  refine ⟨⟨by simp [embedOne], fun row hrow ↦ ?_⟩, fun row hrow z hz ↦ ?_⟩
  · simp only [embedOne, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, _, rfl⟩ := hrow; split_ifs; · cases val <;> simp
    · simp
  · simp only [embedOne, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, _, rfl⟩ := hrow
    split_ifs at hz
    · cases val with
      | none => simp only [List.mem_replicate] at hz; rw [hz.2]; simp
      | some v =>
        simp only [List.mem_map, List.mem_range] at hz
        obtain ⟨d, _, rfl⟩ := hz; split_ifs <;> simp
    · simp only [List.mem_replicate] at hz; rw [hz.2]; simp

private theorem getD_embedOne {n M r d : ℕ} (hr : r ≤ n) (hd : d ≤ M)
    (f : Finset (Fin n) → Option ℕ) (S : Finset (Fin n)) :
    ((embedOne n M S.card (f S)).getD r []).getD d 0 =
      (rankedSlice (polyEmbed (R := ℤ) (fun T ↦ optToWithTop (f T))) r S).coeff d := by
  rw [List.getD_eq_getElem (embedOne n M S.card (f S)) [] (by simp [embedOne]; omega)]
  simp only [embedOne, List.getElem_map, List.getElem_range]
  rw [rankedSlice_apply]
  by_cases hrc : r = S.card
  · subst hrc; simp only [↓reduceIte]
    cases hf : f S with
    | none =>
      rw [polyEmbed_top (by simp [hf, optToWithTop]), Polynomial.coeff_zero]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
    | some v =>
      rw [polyEmbed_coe (v := v) (by simp [hf, optToWithTop]), Polynomial.coeff_X_pow]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
  · simp only [Ne.symm hrc, ↓reduceIte, Polynomial.coeff_zero]
    simp only [hrc, ↓reduceIte]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]

private theorem getD_gridAdd {n M r d : ℕ} {A B : PolyGrid}
    (hA : GridShape n M A) (hr : r ≤ n) (hd : d ≤ M) :
    ((gridAdd A B).getD r []).getD d 0 = (A.getD r []).getD d 0 + (B.getD r []).getD d 0 := by
  have hrA : r < A.length := by rw [hA.1]; omega
  have hdA : d < (A.getD r []).length := by
    rw [List.getD_eq_getElem A [] hrA, hA.2 _ (List.getElem_mem hrA)]; omega
  rw [List.getD_eq_getElem (gridAdd A B) [] (by simp [gridAdd, hA.1]; omega)]
  simp only [gridAdd, List.getElem_map, List.getElem_range, rowAdd]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hdA),
    List.getElem_map, List.getElem_range]

theorem gridBound_gridAdd {n M K : ℕ} {A B : PolyGrid}
    (hA : GridBound n M K A) (hB : GridBound n M K B) : GridBound n M (K + 1) (gridAdd A B) := by
  refine ⟨⟨by simp [gridAdd, hA.1.1], fun row hrow ↦ ?_⟩, fun row hrow z hz ↦ ?_⟩
  · simp only [gridAdd, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [rowAdd, List.length_map, List.length_range]
    rw [List.getD_eq_getElem A [] hr]; exact hA.1.2 _ (List.getElem_mem hr)
  · simp only [gridAdd, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [rowAdd, List.mem_map, List.mem_range] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    have hrB : r < B.length := by rw [hB.1.1, ← hA.1.1]; exact hr
    have hdA_len : A[r].length = M + 1 := hA.1.2 _ (List.getElem_mem hr)
    have hdB_len : B[r].length = M + 1 := hB.1.2 _ (List.getElem_mem hrB)
    have hd_lt : d < M + 1 := by rw [List.getD_eq_getElem A [] hr] at hd; omega
    have h1 : ((A.getD r []).getD d 0).natAbs.size ≤ K := by
      rw [List.getD_eq_getElem A [] hr, List.getD_eq_getElem A[r] 0 (by omega)]
      exact hA.2 _ (List.getElem_mem hr) _ (List.getElem_mem _)
    have h2 : ((B.getD r []).getD d 0).natAbs.size ≤ K := by
      rw [List.getD_eq_getElem B [] hrB, List.getD_eq_getElem B[r] 0 (by omega)]
      exact hB.2 _ (List.getElem_mem hrB) _ (List.getElem_mem _)
    have := Int.size_natAbs_add_le ((A.getD r []).getD d 0) ((B.getD r []).getD d 0); omega

private theorem getD_gridSub {n M r d : ℕ} {A B : PolyGrid}
    (hA : GridShape n M A) (hr : r ≤ n) (hd : d ≤ M) :
    ((gridSub A B).getD r []).getD d 0 = (A.getD r []).getD d 0 - (B.getD r []).getD d 0 := by
  have hrA : r < A.length := by rw [hA.1]; omega
  have hdA : d < (A.getD r []).length := by
    rw [List.getD_eq_getElem A [] hrA, hA.2 _ (List.getElem_mem hrA)]; omega
  rw [List.getD_eq_getElem (gridSub A B) [] (by simp [gridSub, hA.1]; omega)]
  simp only [gridSub, List.getElem_map, List.getElem_range, rowSub]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hdA),
    List.getElem_map, List.getElem_range]

theorem gridBound_gridSub {n M K : ℕ} {A B : PolyGrid}
    (hA : GridBound n M K A) (hB : GridBound n M K B) : GridBound n M (K + 1) (gridSub A B) := by
  refine ⟨⟨by simp [gridSub, hA.1.1], fun row hrow ↦ ?_⟩, fun row hrow z hz ↦ ?_⟩
  · simp only [gridSub, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [rowSub, List.length_map, List.length_range]
    rw [List.getD_eq_getElem A [] hr]; exact hA.1.2 _ (List.getElem_mem hr)
  · simp only [gridSub, List.mem_map, List.mem_range] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [rowSub, List.mem_map, List.mem_range] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    have hrB : r < B.length := by rw [hB.1.1, ← hA.1.1]; exact hr
    have hdA_len : A[r].length = M + 1 := hA.1.2 _ (List.getElem_mem hr)
    have hdB_len : B[r].length = M + 1 := hB.1.2 _ (List.getElem_mem hrB)
    have hd_lt : d < M + 1 := by rw [List.getD_eq_getElem A [] hr] at hd; omega
    have h1 : ((A.getD r []).getD d 0).natAbs.size ≤ K := by
      rw [List.getD_eq_getElem A [] hr, List.getD_eq_getElem A[r] 0 (by omega)]
      exact hA.2 _ (List.getElem_mem hr) _ (List.getElem_mem _)
    have h2 : ((B.getD r []).getD d 0).natAbs.size ≤ K := by
      rw [List.getD_eq_getElem B [] hrB, List.getD_eq_getElem B[r] 0 (by omega)]
      exact hB.2 _ (List.getElem_mem hrB) _ (List.getElem_mem _)
    have := Int.size_natAbs_sub_le ((A.getD r []).getD d 0) ((B.getD r []).getD d 0); omega

theorem gridBound_mulCell {n M K : ℕ} {c : ZetaCell}
    (h1 : GridBound n M K c.2.1) (h2 : GridBound n M K c.2.2) :
    GridBound n M (2 * K + n + M + 2) (mulCell ((n, M), c)).2 := by
  have hsz_le (k : ℕ) : k.size ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  refine ⟨⟨by simp [mulCell], fun row hrow ↦ ?_⟩, fun row hrow z hz ↦ ?_⟩
  · simp only [mulCell, List.mem_map, List.mem_range] at hrow; obtain ⟨_, _, rfl⟩ := hrow; simp
  · simp only [mulCell, List.mem_map, List.mem_range] at hrow; obtain ⟨r, hr, rfl⟩ := hrow
    simp only [List.mem_map, List.mem_range] at hz; obtain ⟨d, hd, rfl⟩ := hz
    have houter : ∀ x ∈ (List.range (r + 1)).map (fun a ↦
        ((List.range (d + 1)).map fun t ↦
          (c.2.1.getD a []).getD t 0 * (c.2.2.getD (r - a) []).getD (d - t) 0).sum),
        x.natAbs.size ≤ 2 * K + M + 1 := by
      intro x hx; simp only [List.mem_map, List.mem_range] at hx; obtain ⟨a, ha, rfl⟩ := hx
      have hinner : ∀ y ∈ (List.range (d + 1)).map (fun t ↦
          (c.2.1.getD a []).getD t 0 * (c.2.2.getD (r - a) []).getD (d - t) 0),
          y.natAbs.size ≤ 2 * K := by
        intro y hy; simp only [List.mem_map, List.mem_range] at hy; obtain ⟨t, ht, rfl⟩ := hy
        have ha_lt : a < c.2.1.length := by rw [h1.1.1]; omega
        have hra_lt : r - a < c.2.2.length := by rw [h2.1.1]; omega
        have hs1 : ((c.2.1.getD a []).getD t 0).natAbs.size ≤ K := by
          rw [List.getD_eq_getElem _ _ ha_lt,
            List.getD_eq_getElem _ _ (by rw [h1.1.2 _ (List.getElem_mem ha_lt)]; omega)]
          exact h1.2 _ (List.getElem_mem ha_lt) _ (List.getElem_mem _)
        have hs2 : ((c.2.2.getD (r - a) []).getD (d - t) 0).natAbs.size ≤ K := by
          rw [List.getD_eq_getElem _ _ hra_lt,
            List.getD_eq_getElem _ _ (by rw [h2.1.2 _ (List.getElem_mem hra_lt)]; omega)]
          exact h2.2 _ (List.getElem_mem hra_lt) _ (List.getElem_mem _)
        have := Int.size_natAbs_mul_le ((c.2.1.getD a []).getD t 0)
          ((c.2.2.getD (r - a) []).getD (d - t) 0); omega
      have hsum := Int.size_natAbs_sum_le hinner
      simp only [List.length_map, List.length_range] at hsum; have := hsz_le (d + 1); omega
    have hsum := Int.size_natAbs_sum_le houter
    simp only [List.length_map, List.length_range] at hsum; have := hsz_le (r + 1); omega

private theorem list_sum_map_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem finRange_take_succ (n i : ℕ) (hi : i < n) :
    (List.finRange n).take (i + 1) = (List.finRange n).take i ++ [⟨i, hi⟩] := by
  rw [List.take_succ_eq_append_getElem (by simp [hi])]; simp

private theorem iterate_zetaCombine_eq {n M : ℕ} (hn : 0 < n)
    (f g : Finset (Fin n) → Option ℕ) (i : ℕ) (hi : i ≤ n) :
    ∃ G : Finset (Fin n) → ZetaCell,
      (passStep zetaCombine)^[i] (tabulateLSB n fun bs ↦
        let S := setOfBits n bs; embedCell ((n, M), (S.card, f S, g S))) =
      tabulateLSB n (fun bs ↦ G (setOfBits n (bs.rotate (n - i)))) ∧
      ∀ S : Finset (Fin n),
        (G S).1 = (S.card, g S) ∧ GridBound n M (1 + i) (G S).2.1 ∧
        GridBound n M (1 + i) (G S).2.2 ∧
        (∀ r ≤ n, ∀ d ≤ M, ((G S).2.1.getD r []).getD d 0 =
          yatesTransform (1 : ℤ) ((List.finRange n).take i)
            (fun T ↦ (rankedSlice (polyEmbed (R := ℤ) (fun U ↦ optToWithTop (f U))) r T).coeff d)
            S) ∧
        (∀ r ≤ n, ∀ d ≤ M, ((G S).2.2.getD r []).getD d 0 =
          yatesTransform (1 : ℤ) ((List.finRange n).take i)
            (fun T ↦ (rankedSlice (polyEmbed (R := ℤ) (fun U ↦ optToWithTop (g U))) r T).coeff d)
            S) := by
  induction i with
  | zero =>
    refine ⟨fun S ↦ embedCell ((n, M), (S.card, f S, g S)), ?_, fun S ↦ ?_⟩
    · simp only [Function.iterate_zero_apply, Nat.sub_zero]
      exact tabulateLSB_congr fun bs hbs ↦ by
        rw [show bs.rotate n = bs from by rw [← hbs, List.rotate_length]]
    · exact ⟨rfl, gridBound_embedOne n M _ _, gridBound_embedOne n M _ _,
        fun r hr d hd ↦ by simp only [List.take_zero, yatesTransform, embedCell]
                           exact getD_embedOne hr hd f S,
        fun r hr d hd ↦ by simp only [List.take_zero, yatesTransform, embedCell]
                           exact getD_embedOne hr hd g S⟩
  | succ i ih =>
    obtain ⟨G, htab, hspec⟩ := ih (by omega)
    have hilt : i < n := by omega
    rw [Function.iterate_succ_apply', htab, passStep_tabulateLSB_rotate hn hilt]
    refine ⟨fun S ↦ if ⟨i, hilt⟩ ∈ S then zetaCombine (G (S.erase ⟨i, hilt⟩)) (G S) else G S,
      rfl, fun S ↦ ?_⟩
    obtain ⟨hmeta, hb1, hb2, hfG, hgG⟩ := hspec S
    obtain ⟨_, hb1e, hb2e, hfGe, hgGe⟩ := hspec (S.erase ⟨i, hilt⟩)
    by_cases hmem : (⟨i, hilt⟩ : Fin n) ∈ S
    · simp only [hmem, ↓reduceIte, zetaCombine]
      refine ⟨hmeta, gridBound_gridAdd hb1e hb1, gridBound_gridAdd hb2e hb2, ?_, ?_⟩
      · intro r hr d hd
        rw [getD_gridAdd hb1e.1 hr hd, hfGe r hr d hd, hfG r hr d hd,
          finRange_take_succ n i hilt, yatesTransform_append, yatesTransform_cons,
          yatesTransform_nil, yatesPass]
        simp only [hmem, ↓reduceIte, one_zsmul, add_comm]
      · intro r hr d hd
        rw [getD_gridAdd hb2e.1 hr hd, hgGe r hr d hd, hgG r hr d hd,
          finRange_take_succ n i hilt, yatesTransform_append, yatesTransform_cons,
          yatesTransform_nil, yatesPass]
        simp only [hmem, ↓reduceIte, one_zsmul, add_comm]
    · simp only [hmem, ↓reduceIte]
      have hinc : ∀ {K : ℕ} {A : PolyGrid}, GridBound n M K A → GridBound n M (K + 1) A :=
        fun h ↦ ⟨h.1, fun row hr z hz ↦ (h.2 row hr z hz).trans (Nat.le_succ _)⟩
      refine ⟨hmeta, hinc hb1, hinc hb2, ?_, ?_⟩
      · intro r hr d hd
        rw [hfG r hr d hd, finRange_take_succ n i hilt, yatesTransform_append,
          yatesTransform_cons, yatesTransform_nil, yatesPass]
        simp only [hmem, ↓reduceIte]
      · intro r hr d hd
        rw [hgG r hr d hd, finRange_take_succ n i hilt, yatesTransform_append,
          yatesTransform_cons, yatesTransform_nil, yatesPass]
        simp only [hmem, ↓reduceIte]

private theorem iterate_mobiusCombine_eq {n M K : ℕ} (hn : 0 < n)
    (G₀ : Finset (Fin n) → MobiusCell) (hG₀ : ∀ S, GridBound n M K (G₀ S).2) (i : ℕ) (hi : i ≤ n) :
    ∃ G : Finset (Fin n) → MobiusCell,
      (passStep mobiusCombine)^[i] (tabulateLSB n fun bs ↦ G₀ (setOfBits n bs)) =
        tabulateLSB n (fun bs ↦ G (setOfBits n (bs.rotate (n - i)))) ∧
      ∀ S : Finset (Fin n),
        (G S).1 = (G₀ S).1 ∧ GridBound n M (K + i) (G S).2 ∧
        (∀ r ≤ n, ∀ d ≤ M, ((G S).2.getD r []).getD d 0 =
          yatesTransform (-1 : ℤ) ((List.finRange n).take i)
            (fun T ↦ ((G₀ T).2.getD r []).getD d 0) S) := by
  induction i with
  | zero =>
    refine ⟨G₀, ?_, fun S ↦ ⟨rfl, hG₀ S, fun _ _ _ _ ↦ rfl⟩⟩
    simp only [Function.iterate_zero_apply, Nat.sub_zero]
    exact tabulateLSB_congr fun bs hbs ↦ by
      rw [show bs.rotate n = bs from by rw [← hbs, List.rotate_length]]
  | succ i ih =>
    obtain ⟨G, htab, hspec⟩ := ih (by omega)
    have hilt : i < n := by omega
    rw [Function.iterate_succ_apply', htab, passStep_tabulateLSB_rotate hn hilt]
    refine ⟨fun S ↦ if ⟨i, hilt⟩ ∈ S then mobiusCombine (G (S.erase ⟨i, hilt⟩)) (G S) else G S,
      rfl, fun S ↦ ?_⟩
    obtain ⟨hmeta, hb, hval⟩ := hspec S
    obtain ⟨_, hbe, hvale⟩ := hspec (S.erase ⟨i, hilt⟩)
    by_cases hmem : (⟨i, hilt⟩ : Fin n) ∈ S
    · simp only [hmem, ↓reduceIte, mobiusCombine]
      refine ⟨hmeta, by simpa only [Nat.add_assoc] using gridBound_gridSub hb hbe,
        fun r hr d hd ↦ ?_⟩
      rw [getD_gridSub hb.1 hr hd, hval r hr d hd, hvale r hr d hd,
        finRange_take_succ n i hilt, yatesTransform_append, yatesTransform_cons,
        yatesTransform_nil, yatesPass]
      simp only [hmem, ↓reduceIte, neg_one_zsmul, sub_eq_add_neg]
    · simp only [hmem, ↓reduceIte]
      refine ⟨hmeta, ⟨hb.1, fun row hr z hz ↦ (hb.2 row hr z hz).trans (by omega)⟩,
        fun r hr d hd ↦ ?_⟩
      rw [hval r hr d hd, finRange_take_succ n i hilt, yatesTransform_append,
        yatesTransform_cons, yatesTransform_nil, yatesPass]
      simp only [hmem, ↓reduceIte]

theorem convStage_eq {n M : ℕ} (hn : 0 < n) (f g : Finset (Fin n) → Option ℕ)
    (hB : ∀ Y : Finset (Fin n), ∀ A ∈ Y.powerset, ∀ a b : ℕ,
      optToWithTop (f A) = a → optToWithTop (g (Y \ A)) = b → a + b ≤ M) :
    ∃ h : Finset (Fin n) → Option ℕ,
      convStage ((n, M), tabulateLSB n fun bs ↦ let S := setOfBits n bs; (S.card, f S, g S)) =
      ((n, M), tabulateLSB n fun bs ↦ let S := setOfBits n bs; (S.card, h S, g S)) ∧
      ∀ S : Finset (Fin n),
        optToWithTop (h S) = minSumConv (fun T ↦ optToWithTop (f T))
          (fun T ↦ optToWithTop (g T)) S := by
  have hfin_nodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_sub : ∀ S : Finset (Fin n), S ⊆ (List.finRange n).toFinset := fun S x _ ↦
    List.mem_toFinset.mpr (List.mem_finRange x)
  have htake_all : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  unfold convStage
  dsimp only
  rw [map_tabulateLSB]
  obtain ⟨Gz, htabZ, hspecZ⟩ := iterate_zetaCombine_eq (M := M) hn f g n le_rfl
  rw [htabZ]; simp only [Nat.sub_self, List.rotate_zero, map_tabulateLSB]
  let fP : Finset (Fin n) → Polynomial ℤ := polyEmbed (R := ℤ) (fun T ↦ optToWithTop (f T))
  let gP : Finset (Fin n) → Polynomial ℤ := polyEmbed (R := ℤ) (fun T ↦ optToWithTop (g T))
  let G₀ : Finset (Fin n) → MobiusCell := fun S ↦ mulCell ((n, M), Gz S)
  obtain ⟨Gm, htabM, hspecM⟩ := iterate_mobiusCombine_eq hn G₀
    (fun S ↦ gridBound_mulCell (hspecZ S).2.1 (hspecZ S).2.2.1) n le_rfl
  rw [htabM]; simp only [Nat.sub_self, List.rotate_zero, map_tabulateLSB]
  let h : Finset (Fin n) → Option ℕ := fun S ↦ (readoutCell (M, Gm S)).2.1
  refine ⟨h, ?_, fun S ↦ ?_⟩
  · congr 1
    refine tabulateLSB_congr fun bs _ ↦ ?_
    simp only [readoutCell, h, (hspecM (setOfBits n bs)).1]
    dsimp only [G₀, mulCell]
    simp only [(hspecZ (setOfBits n bs)).1]
  · have hzeta_eq : ∀ S r, r ≤ n → ∀ d ≤ M,
        ((Gz S).2.1.getD r []).getD d 0 = (subsetZeta (rankedSlice fP r) S).coeff d ∧
        ((Gz S).2.2.getD r []).getD d 0 = (subsetZeta (rankedSlice gP r) S).coeff d := by
      intro S r hr d hd
      obtain ⟨_, _, _, hfZ, hgZ⟩ := hspecZ S
      refine ⟨?_, ?_⟩
      · rw [hfZ r hr d hd, htake_all, yatesTransform_apply_of_subset _ hfin_nodup _ (hfin_sub S),
          subsetZeta, Polynomial.finsetSum_coeff]; simp [fP]
      · rw [hgZ r hr d hd, htake_all, yatesTransform_apply_of_subset _ hfin_nodup _ (hfin_sub S),
          subsetZeta, Polynomial.finsetSum_coeff]; simp [gP]
    have hmul_eq : ∀ S r, r ≤ n → ∀ d ≤ M,
        ((G₀ S).2.getD r []).getD d 0 =
          (∑ a ∈ Finset.range (r + 1),
            subsetZeta (rankedSlice fP a) S * subsetZeta (rankedSlice gP (r - a)) S).coeff d := by
      intro S r hr d hd
      rw [List.getD_eq_getElem (G₀ S).2 [] (by simp [G₀, mulCell]; omega)]
      simp only [G₀, mulCell, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
        Polynomial.finsetSum_coeff, list_sum_map_range]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha_le : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (subsetZeta (rankedSlice fP a) S).coeff x *
          (subsetZeta (rankedSlice gP (r - a)) S).coeff y), list_sum_map_range]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [(hzeta_eq S a (by omega) t (by omega)).1,
        (hzeta_eq S (r - a) (by omega) (d - t) (by omega)).2]
    have hmob_eq : ∀ d ≤ M,
        ((Gm S).2.getD S.card []).getD d 0 = (subsetConv fP gP S).coeff d := by
      intro d hd
      have hcard_le : S.card ≤ n := (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
      rw [(hspecM S).2.2 S.card hcard_le d hd, htake_all,
        yatesTransform_neg_one_apply hfin_nodup _ (hfin_sub S),
        ← subsetConv_eq_mobius_zeta fP gP S]
      simp only [subsetMobius, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [hmul_eq T S.card hcard_le d hd, zsmul_eq_mul, zsmul_eq_mul,
        ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    rw [minSumConv_eq_minNonzeroCoeff_subsetConv_of_le (R := ℤ) S (hB S),
      minNonzeroCoeff_eq_find?]
    unfold h readoutCell
    have hm_meta : (Gm S).1 = (S.card, g S) := (hspecM S).1.trans (hspecZ S).1
    simp only [hm_meta]
    have hfind_eq :
        ((List.range (M + 1)).find? fun d ↦
          !(decide (((Gm S).2.getD S.card []).getD d 0 = 0))) =
        ((List.range (M + 1)).find? fun d ↦
          decide ((subsetConv fP gP S).coeff d ≠ 0)) := by
      refine List.find?_congr fun d hd ↦ ?_
      rw [hmob_eq d (Nat.lt_succ_iff.mp (List.mem_range.mp hd))]
      by_cases hz : (subsetConv fP gP S).coeff d = 0 <;> simp [hz]
    rw [hfind_eq]
    cases (List.range (M + 1)).find? (fun d ↦ decide ((subsetConv fP gP S).coeff d ≠ 0)) <;> rfl

/-- Exact correctness of `tmFacilityDecide`: `tmFacilityDecide x = true ↔ x ∈ KMedianFacility`. -/
theorem tmFacilityDecide_eq_true_iff (x : KMedianFacilityInstance) :
    tmFacilityDecide x = true ↔ x ∈ KMedianFacility := by
  rw [mem_kMedianFacility_iff]
  unfold tmFacilityDecide
  by_cases hvalid : x.dist.length = x.numClients + x.numFacilities ∧ 1 ≤ x.k
  · have hcond : (decide (x.dist.length = x.numClients + x.numFacilities) && decide (1 ≤ x.k)) =
        true := by simp [hvalid]
    simp only [hcond, ↓reduceIte]
    by_cases hn0 : x.numClients = 0
    · simp only [hn0, decide_true, ↓reduceIte, true_iff]
      refine ⟨hn0 ▸ hvalid.1, hvalid.2, ?_⟩
      let cl0 : FacilityClustering (Fin x.numClients) (Fin x.numFacilities) x.k :=
        ⟨∅, Nat.zero_le _, fun i ↦ False.elim (by have := i.isLt; omega),
          fun i ↦ False.elim (by have := i.isLt; omega)⟩
      have : IsEmpty (Fin x.numClients) := ⟨fun i ↦ by have := i.isLt; omega⟩
      exact ⟨cl0, by simp [FacilityClustering.cost_eq_sum]⟩
    · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : x.numFacilities = 0
      · simp only [hm0, decide_true, ↓reduceIte, Bool.false_eq_true, false_iff, not_and, not_exists]
        intro _ _ cl _; have := (cl.assign ⟨0, by omega⟩).isLt; omega
      · simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hn_pos : 0 < x.numClients := by omega
        have hm_pos : 0 < x.numFacilities := by omega
        have hn_eq : boundedNatToUnary x.dist.length x.numClients = x.numClients := by
          rw [boundedNatToUnary_eq_min, hvalid.1]; omega
        have hm_eq : x.dist.length - x.numClients = x.numFacilities := by omega
        have hk'_eq : boundedNatToUnary x.numClients x.k = min x.k x.numClients := by
          rw [boundedNatToUnary_eq_min, min_comm]
        simp only [hn_eq, hm_eq, hk'_eq]
        let n := x.numClients; let m := x.numFacilities; let D := maxMatDist x.dist
        let M := n * D; let d : Fin n → Fin m → ℕ := x.clientFacDist
        have hcost_le : ∀ (i : ℕ) (S : Finset (Fin n)) (v : ℕ),
            facilityOptCost d i S = v → v ≤ S.card * D := by
          intro i S v hv
          have hle : facilityOptCost d i S ≤ ((S.card * D : ℕ) : WithTop ℕ) := by
            by_cases hi0 : i = 0
            · subst hi0; rw [facilityOptCost_zero] at hv ⊢
              split_ifs at hv with hS
              · subst hS; simp
              · exact absurd hv WithTop.top_ne_coe
            · have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
              exact facilityOptCost_le_card_mul_max d
                (fun a b ↦ matDist_le_maxMatDist x.dist a.1 (n + b.1)) (by omega) S
          rw [hv] at hle; exact WithTop.coe_le_coe.mp hle
        have hiter : ∀ r : ℕ, ∃ f_r : Finset (Fin n) → Option ℕ,
            convStage^[r] ((n, M), buildCost1Table x.dist n m) =
              ((n, M), tabulateLSB n fun bs ↦
                let S := setOfBits n bs
                (S.card, f_r S,
                  minNatList ((List.range m).map fun f ↦ ∑ u ∈ S, matDist x.dist u.1 (n + f)))) ∧
            ∀ S : Finset (Fin n), optToWithTop (f_r S) = facilityOptCost d (r + 1) S := by
          intro r
          induction r with
          | zero =>
            exact ⟨fun S ↦
                minNatList ((List.range m).map fun f ↦ ∑ u ∈ S, matDist x.dist u.1 (n + f)),
              by simp [buildCost1Table_eq], optToWithTop_minNatList_eq_cost1 x.dist n m hm_pos⟩
          | succ r ih =>
            obtain ⟨f_r, htab, hspec⟩ := ih
            rw [Function.iterate_succ_apply', htab]
            let g₁ : Finset (Fin n) → Option ℕ := fun S ↦
              minNatList ((List.range m).map fun f ↦ ∑ u ∈ S, matDist x.dist u.1 (n + f))
            have hg₁ := optToWithTop_minNatList_eq_cost1 x.dist n m hm_pos
            obtain ⟨h_next, hconv, hh_spec⟩ :=
              convStage_eq (M := M) hn_pos f_r g₁ fun Y A hA a b ha hb ↦ by
              rw [hspec A] at ha; rw [hg₁ (Y \ A)] at hb
              have h1 := hcost_le (r + 1) A a ha; have h2 := hcost_le 1 (Y \ A) b hb
              have hAY : A ⊆ Y := Finset.mem_powerset.mp hA
              have hcard : A.card + (Y \ A).card = Y.card := by
                rw [Finset.card_sdiff_of_subset hAY]; have := Finset.card_le_card hAY; omega
              have hYle : Y.card ≤ n := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin n)
              calc a + b ≤ A.card * D + (Y \ A).card * D := Nat.add_le_add h1 h2
                _ = (A.card + (Y \ A).card) * D := (Nat.add_mul _ _ _).symm
                _ = Y.card * D := by rw [hcard]
                _ ≤ n * D := Nat.mul_le_mul_right D hYle
            have hf_fn : (fun T ↦ optToWithTop (f_r T)) = facilityOptCost d (r + 1) := funext hspec
            have hg_fn : (fun T ↦ optToWithTop (g₁ T)) = facilityOptCost d 1 := funext hg₁
            exact ⟨h_next, hconv, fun S ↦ by
              rw [hh_spec S, hf_fn, hg_fn]; exact (obs_fl_dp d (r + 1) S).symm⟩
        obtain ⟨fK, htabK, hspecK⟩ := hiter (min x.k n - 1)
        rw [htabK]; simp only [foldl_last_tabulateLSB, setOfBits_replicate_true]
        have hk'_pos : 1 ≤ min x.k n := le_min hvalid.2 hn_pos
        have hopt : optToWithTop (fK Finset.univ) = facilityOptCost d x.k Finset.univ := by
          rw [hspecK Finset.univ, show min x.k n - 1 + 1 = min x.k n by omega]
          have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
          rw [facilityOptCost_eq_min_card d x.k Finset.univ, hcard]
        have hcl_iff : (∃ cl : FacilityClustering (Fin n) (Fin m) x.k, cl.cost d ≤ x.bound) ↔
            facilityOptCost d x.k Finset.univ ≤ (x.bound : WithTop ℕ) := by
          constructor
          · rintro ⟨cl, hcl⟩
            let cl' : FacilityClustering {u : Fin n // u ∈ (Finset.univ : Finset (Fin n))}
                (Fin m) x.k :=
              ⟨cl.centers, cl.card_centers_le, fun u ↦ cl.assign u.1, fun u ↦ cl.assign_mem u.1⟩
            have hc : cl'.cost (fun u f ↦ d u.1 f) = cl.cost d :=
              Finset.sum_coe_sort Finset.univ (fun u ↦ d u (cl.assign u))
            exact (facilityOptCost_le d cl').trans (WithTop.coe_le_coe.mpr (hc.symm ▸ hcl))
          · intro hle
            cases hrec : reconstructFacilityClustering d x.k with
            | none =>
              rw [(reconstructFacilityClustering_spec d x.k).1.mp hrec] at hle
              exact absurd hle (not_le_of_gt (WithTop.coe_lt_top x.bound))
            | some cl =>
              rw [← (reconstructFacilityClustering_spec d x.k).2 cl hrec] at hle
              exact ⟨cl, WithTop.coe_le_coe.mp hle⟩
        rw [hcl_iff, ← hopt]
        cases fK Finset.univ <;> simp [optToWithTop, hvalid.1, hvalid.2]
  · have hcond : (decide (x.dist.length = x.numClients + x.numFacilities) && decide (1 ≤ x.k)) =
        false := by
      cases h1 : decide (x.dist.length = x.numClients + x.numFacilities) <;>
        cases h2 : decide (1 ≤ x.k) <;> simp_all
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, false_iff]
    rintro ⟨h1, h2, _⟩; exact hvalid ⟨h1, h2⟩

end Papers.arxiv_2208_06847
