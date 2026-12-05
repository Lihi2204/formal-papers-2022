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
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
public import CslibFrontier.Foundations.BooleanAnalysis.SubsetZeta
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming and Fast Min-Sum Subset Convolution (Section 6, Theory & FFT)

Formalizes the mathematical core and arithmetic-query complexity of Section 6 (`main.tex:1079-1102`)
of Fomin, Golovach, Inamdar, Purohit, and Saurabh, *Exact Exponential Algorithms for Clustering
Problems* (`arXiv:2208.06847`):

* **Observation 2 (`obs:fl-dp`, `main.tex:1084-1086`)**:
  Defines `facilityOptCost d i Y : WithTop ℕ` (minimum cost of clustering client subset `Y` into at
  most `i` clusters using facilities `F`) and `minSumConv f g Y`, and proves
  `facilityOptCost d (i + 1) Y = minSumConv (facilityOptCost d i) (facilityOptCost d 1) Y`, together
  with `facilityOptCost d k Y = facilityOptCost d (min k Y.card) Y` (justifying `≤ n` stages).
* **Fast Subset Convolution (`main.tex:1089-1093`, Björklund–Husfeldt–Koivisto 2007; Cygan et al.
  Theorems 10.15 & 10.17)**:
  Proves the ranked Zeta–Pointwise–Möbius factorization `subsetConv_eq_mobius_zeta` and the
  polynomial-embedding characterization `minSumConv_eq_minNonzeroCoeff_subsetConv`.
* **Proposition 2 (`lem:subset-conv`, `main.tex:1094-1096`)**:
  Constructs an explicit arithmetic-query program `minSumConvQuery` (`FreeM (ArithQuery α)`) using
  Yates's fast zeta/Möbius transforms and Cooley–Tukey FFT polynomial multiplication
  (`Cslib.Query.fftMul`), proves its exact correctness under the honest oracle on `ℂ`, and bounds
  its total arithmetic query count by `O(2^n · (n + 1)^2 · (M + 1) · log(M + 2))`.
-/

public section

namespace Papers.arxiv_2208_06847

open Cslib Cslib.Algorithms.Lean Cslib.BitString Cslib.Query Cslib.Query.ArithQuery
  Finset Polynomial

/-! ### Observation 2: Facility-Location Dynamic Programming Recurrence (`main.tex:1083-1088`) -/

/-- Minimum cost of clustering the client subset `Y : Finset X` into at most `i` clusters using
facilities from `F` (`cost_i(Y)` in `main.tex:1083`). Returns `⊤` when no valid clustering exists
(e.g. `i = 0` with `Y ≠ ∅`, or `F` empty with `Y ≠ ∅`). -/
noncomputable def facilityOptCost {X F : Type*} [DecidableEq F]
    (d : X → F → ℕ) (i : ℕ) (Y : Finset X) : WithTop ℕ :=
  ⨅ (cl : FacilityClustering {x : X // x ∈ Y} F i),
    ((cl.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ)

/-- Min-sum subset convolution `(f ⊕ g)(Y) = min_{A ⊔ B = Y} (f(A) + g(B))` (`main.tex:1093`). -/
noncomputable def minSumConv {X : Type*} [DecidableEq X]
    (f g : Finset X → WithTop ℕ) (Y : Finset X) : WithTop ℕ :=
  ⨅ A ∈ Y.powerset, (f A + g (Y \ A))

/-- Every subset `A ⊆ Y` gives an upper bound `minSumConv f g Y ≤ f A + g (Y \ A)`. -/
theorem minSumConv_le {X : Type*} [DecidableEq X]
    (f g : Finset X → WithTop ℕ) {Y A : Finset X} (hA : A ⊆ Y) :
    minSumConv f g Y ≤ f A + g (Y \ A) :=
  iInf₂_le A (Finset.mem_powerset.mpr hA)

/-- `b ≤ minSumConv f g Y` iff `b ≤ f A + g (Y \ A)` for every `A ⊆ Y`. -/
theorem le_minSumConv_iff {X : Type*} [DecidableEq X]
    (f g : Finset X → WithTop ℕ) {Y : Finset X} {b : WithTop ℕ} :
    b ≤ minSumConv f g Y ↔ ∀ A ⊆ Y, b ≤ f A + g (Y \ A) := by
  simp only [minSumConv, le_iInf₂_iff, Finset.mem_powerset]

/-- Every valid `i`-clustering on `Y` upper-bounds `facilityOptCost d i Y`. -/
theorem facilityOptCost_le {X F : Type*} [DecidableEq F]
    (d : X → F → ℕ) {i : ℕ} {Y : Finset X}
    (cl : FacilityClustering {x : X // x ∈ Y} F i) :
    facilityOptCost d i Y ≤ ((cl.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) :=
  iInf_le _ cl

/-- `facilityOptCost d i Y` is bounded below by `b` iff every clustering on `Y` has cost `≥ b`. -/
theorem le_facilityOptCost_iff {X F : Type*} [DecidableEq F]
    (d : X → F → ℕ) {i : ℕ} {Y : Finset X} {b : WithTop ℕ} :
    b ≤ facilityOptCost d i Y ↔
      ∀ cl : FacilityClustering {x : X // x ∈ Y} F i,
        b ≤ ((cl.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) :=
  le_iInf_iff

/-- Whenever `facilityOptCost d i Y` is finite (`= (v : ℕ)`), some valid clustering attains it. -/
theorem exists_clustering_of_facilityOptCost_eq {X F : Type*} [DecidableEq F]
    (d : X → F → ℕ) {i : ℕ} {Y : Finset X} {v : ℕ}
    (hv : facilityOptCost d i Y = (v : WithTop ℕ)) :
    ∃ cl : FacilityClustering {x : X // x ∈ Y} F i, cl.cost (fun x f ↦ d x.1 f) = v := by
  classical
  have hne : Nonempty (FacilityClustering {x : X // x ∈ Y} F i) := by
    by_contra h
    have : IsEmpty (FacilityClustering {x : X // x ∈ Y} F i) := not_nonempty_iff.mp h
    rw [facilityOptCost, iInf_of_empty] at hv
    exact WithTop.top_ne_coe hv
  let S : Set ℕ := {c : ℕ | ∃ cl : FacilityClustering {x : X // x ∈ Y} F i,
    cl.cost (fun x f ↦ d x.1 f) = c}
  have hSne : S.Nonempty := ⟨hne.some.cost _, hne.some, rfl⟩
  set m := Nat.find hSne
  obtain ⟨cl_m, hcl_m⟩ := Nat.find_spec hSne
  have hle : facilityOptCost d i Y ≤ (m : WithTop ℕ) := by
    dsimp only [m]
    rw [← hcl_m]
    exact facilityOptCost_le d cl_m
  have hge : (m : WithTop ℕ) ≤ facilityOptCost d i Y := by
    rw [le_facilityOptCost_iff]
    intro cl
    exact WithTop.coe_le_coe.mpr (Nat.find_min' hSne ⟨cl, rfl⟩)
  have heq : (v : WithTop ℕ) = (m : WithTop ℕ) := by
    rw [← hv]; exact le_antisymm hle hge
  exact ⟨cl_m, hcl_m.trans (WithTop.coe_eq_coe.mp heq).symm⟩

/-- For `i = 0`, `facilityOptCost d 0 ∅ = 0` and `facilityOptCost d 0 Y = ⊤` for `Y ≠ ∅`. -/
theorem facilityOptCost_zero {X F : Type*} [DecidableEq X] [DecidableEq F]
    (d : X → F → ℕ) (Y : Finset X) :
    facilityOptCost d 0 Y = if Y = ∅ then 0 else ⊤ := by
  split_ifs with hY
  · subst hY
    refine le_antisymm ?_ (by simp)
    let cl : FacilityClustering {x : X // x ∈ (∅ : Finset X)} F 0 :=
      ⟨∅, le_rfl, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
        fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
    have h0 : cl.cost (W := ℕ) (fun x f ↦ d x.1 f) = 0 := by
      rw [FacilityClustering.cost_eq_sum]
      have : IsEmpty {x : X // x ∈ (∅ : Finset X)} := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      simp
    exact (facilityOptCost_le d cl).trans (by rw [h0]; rfl)
  · rw [eq_top_iff, le_facilityOptCost_iff]
    intro cl
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hY
    have hmem := cl.assign_mem ⟨x, hx⟩
    have h0 : cl.centers = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp cl.card_centers_le)
    rw [h0] at hmem
    exact False.elim (Finset.notMem_empty _ hmem)

/-- For `i = 1`, `facilityOptCost d 1 Y = 0` when `Y = ∅`, and `⨅ c : F, ∑ x ∈ Y, d x c`
when `Y ≠ ∅` (`main.tex:1083`). -/
theorem facilityOptCost_one {X F : Type*} [DecidableEq X] [DecidableEq F]
    (d : X → F → ℕ) (Y : Finset X) :
    facilityOptCost d 1 Y =
      if Y = ∅ then 0 else ⨅ c : F, ((∑ x ∈ Y, d x c : ℕ) : WithTop ℕ) := by
  split_ifs with hY
  · subst hY
    refine le_antisymm ?_ (by simp)
    let cl : FacilityClustering {x : X // x ∈ (∅ : Finset X)} F 1 :=
      ⟨∅, Nat.zero_le 1, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
        fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
    have h0 : cl.cost (W := ℕ) (fun x f ↦ d x.1 f) = 0 := by
      rw [FacilityClustering.cost_eq_sum]
      have : IsEmpty {x : X // x ∈ (∅ : Finset X)} := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
      simp
    exact (facilityOptCost_le d cl).trans (by rw [h0]; rfl)
  · refine le_antisymm ?_ ?_
    · rw [le_iInf_iff]
      intro c
      let cl : FacilityClustering {x : X // x ∈ Y} F 1 :=
        ⟨{c}, by simp, fun _ ↦ c, fun _ ↦ Finset.mem_singleton_self c⟩
      have hcost : cl.cost (W := ℕ) (fun x f ↦ d x.1 f) = ∑ x ∈ Y, d x c := by
        rw [FacilityClustering.cost_eq_sum]
        exact Finset.sum_coe_sort Y (fun x ↦ d x c)
      exact (facilityOptCost_le d cl).trans (by rw [hcost])
    · rw [le_facilityOptCost_iff]
      intro cl
      obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hY
      let c := cl.assign ⟨x₀, hx₀⟩
      have hc_mem : c ∈ cl.centers := cl.assign_mem ⟨x₀, hx₀⟩
      have hassign : ∀ x : {x : X // x ∈ Y}, cl.assign x = c := fun x ↦
        Finset.card_le_one.mp cl.card_centers_le (cl.assign x) (cl.assign_mem x) c hc_mem
      have hcost : cl.cost (W := ℕ) (fun x f ↦ d x.1 f) = ∑ x ∈ Y, d x c := by
        rw [FacilityClustering.cost_eq_sum]
        simp only [hassign]
        exact Finset.sum_coe_sort Y (fun x ↦ d x c)
      rw [hcost]
      exact iInf_le (fun f : F ↦ ((∑ x ∈ Y, d x f : ℕ) : WithTop ℕ)) c

/-- When `i ≥ 1` and `F` is nonempty, `facilityOptCost d i Y` is finite and at most `Y.card * D`
whenever every distance is bounded by `D` (`main.tex:1081`). -/
theorem facilityOptCost_le_card_mul_max {X F : Type*} [DecidableEq F] [Nonempty F]
    (d : X → F → ℕ) {D : ℕ} (hD : ∀ x f, d x f ≤ D) {i : ℕ} (hi : 1 ≤ i) (Y : Finset X) :
    facilityOptCost d i Y ≤ ((Y.card * D : ℕ) : WithTop ℕ) := by
  obtain ⟨f₀⟩ := ‹Nonempty F›
  let cl : FacilityClustering {x : X // x ∈ Y} F i :=
    ⟨{f₀}, by simp [hi], fun _ ↦ f₀, fun _ ↦ Finset.mem_singleton_self f₀⟩
  refine (facilityOptCost_le d cl).trans ?_
  have hle : cl.cost (W := ℕ) (fun x f ↦ d x.1 f) ≤ Y.card * D := by
    rw [FacilityClustering.cost_eq_sum]
    rw [Finset.sum_coe_sort Y (fun x ↦ d x f₀)]
    calc ∑ x ∈ Y, d x f₀
        ≤ ∑ _x ∈ Y, D := Finset.sum_le_sum fun x _ ↦ hD x f₀
      _ = Y.card * D := by simp [smul_eq_mul]
  exact WithTop.coe_le_coe.mpr hle

/-- **Observation 2 (`obs:fl-dp`, `main.tex:1084-1086`)**: For every client subset `Y` and every
`i ≥ 0` (covering all `1 ≤ i + 1 ≤ k`),
`cost_{i+1}(Y) = min_{A ⊔ B = Y} (cost_i(A) + cost_1(B))`. -/
theorem obs_fl_dp {X F : Type*} [DecidableEq X] [DecidableEq F]
    (d : X → F → ℕ) (i : ℕ) (Y : Finset X) :
    facilityOptCost d (i + 1) Y =
      minSumConv (facilityOptCost d i) (facilityOptCost d 1) Y := by
  refine le_antisymm ?_ ?_
  · rw [minSumConv, le_iInf₂_iff]
    intro A hAp
    have hAY : A ⊆ Y := Finset.mem_powerset.mp hAp
    cases hA : facilityOptCost d i A with
    | top => simp
    | coe vA =>
      cases hB : facilityOptCost d 1 (Y \ A) with
      | top => simp
      | coe vB =>
        obtain ⟨clA, hclA⟩ := exists_clustering_of_facilityOptCost_eq d hA
        obtain ⟨clB, hclB⟩ := exists_clustering_of_facilityOptCost_eq d hB
        let C := clA.centers ∪ clB.centers
        have hCcard : C.card ≤ i + 1 :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add clA.card_centers_le clB.card_centers_le)
        let assign : {x : X // x ∈ Y} → F := fun x ↦
          if hx : x.1 ∈ A then clA.assign ⟨x.1, hx⟩
          else clB.assign ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
        let cl : FacilityClustering {x : X // x ∈ Y} F (i + 1) :=
          ⟨C, hCcard, assign, fun x ↦ by
            dsimp only [assign, C]
            split_ifs with hx
            · exact Finset.mem_union_left _ (clA.assign_mem _)
            · exact Finset.mem_union_right _ (clB.assign_mem _)⟩
        refine (facilityOptCost_le d cl).trans ?_
        have hcost : cl.cost (fun x f ↦ d x.1 f) = vA + vB := by
          rw [← hclA, ← hclB]
          simp only [FacilityClustering.cost_eq_sum]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun x : {x : X // x ∈ Y} ↦ x.1 ∈ A)]
          have h1 :
              ∑ x ∈ Finset.univ.filter (fun x : {x : X // x ∈ Y} ↦ x.1 ∈ A),
                  d x.1 (cl.assign x) =
                ∑ x : {x : X // x ∈ A}, d x.1 (clA.assign x) := by
            refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun a : {x : X // x ∈ A} ↦ a.1) h)
            · intro a _; exact ⟨⟨a.1, hAY a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
            · intro x hx
              have hxA : x.1 ∈ A := (Finset.mem_filter.mp hx).2
              simp [cl, assign, hxA]
          have h2 :
              ∑ x ∈ Finset.univ.filter (fun x : {x : X // x ∈ Y} ↦ x.1 ∉ A),
                  d x.1 (cl.assign x) =
                ∑ x : {x : X // x ∈ Y \ A}, d x.1 (clB.assign x) := by
            refine Finset.sum_bij
              (fun x hx ↦ ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩⟩)
              ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro x₁ _ x₂ _ h
              exact Subtype.ext (congrArg (fun a : {x : X // x ∈ Y \ A} ↦ a.1) h)
            · intro b _
              have hb := Finset.mem_sdiff.mp b.2
              exact ⟨⟨b.1, hb.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.2⟩, rfl⟩
            · intro x hx
              have hxA : x.1 ∉ A := (Finset.mem_filter.mp hx).2
              simp [cl, assign, hxA]
          rw [h1, h2]
        rw [hcost]
        exact le_rfl
  · rw [le_facilityOptCost_iff]
    intro cl
    by_cases hCemp : cl.centers = ∅
    · have hYemp : Y = ∅ := by
        ext x
        simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hmem := cl.assign_mem ⟨x, hx⟩
        rw [hCemp] at hmem
        exact Finset.notMem_empty _ hmem
      subst hYemp
      refine (iInf₂_le (∅ : Finset X) (Finset.mem_powerset.mpr (Finset.empty_subset _))).trans ?_
      have h0A : facilityOptCost d i ∅ = 0 := by
        refine le_antisymm ?_ (by simp)
        let cl0 : FacilityClustering {x : X // x ∈ (∅ : Finset X)} F i :=
          ⟨∅, Nat.zero_le _, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2),
            fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
        have hc0 : cl0.cost (W := ℕ) (fun x f ↦ d x.1 f) = 0 := by
          rw [FacilityClustering.cost_eq_sum]
          have : IsEmpty {x : X // x ∈ (∅ : Finset X)} := ⟨fun x ↦ Finset.notMem_empty x.1 x.2⟩
          simp
        exact (facilityOptCost_le d cl0).trans (by rw [hc0]; rfl)
      rw [h0A, Finset.empty_sdiff, facilityOptCost_one]
      simp
    · obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hCemp
      let B : Finset X := Y.filter fun x ↦ ∃ hx : x ∈ Y, cl.assign ⟨x, hx⟩ = c₀
      let A : Finset X := Y \ B
      have hBY : B ⊆ Y := Finset.filter_subset _ _
      have hAY : A ⊆ Y := Finset.sdiff_subset
      have hYA : Y \ A = B := Finset.sdiff_sdiff_eq_self hBY
      have hA_ne : ∀ x : {x : X // x ∈ A}, cl.assign ⟨x.1, hAY x.2⟩ ≠ c₀ := by
        intro x heq
        have hxB : x.1 ∈ B := Finset.mem_filter.mpr ⟨hAY x.2, hAY x.2, heq⟩
        exact (Finset.mem_sdiff.mp x.2).2 hxB
      have hB_eq : ∀ x : {x : X // x ∈ B}, cl.assign ⟨x.1, hBY x.2⟩ = c₀ := by
        intro x
        obtain ⟨_, _, heq⟩ := Finset.mem_filter.mp x.2
        exact heq
      let clA : FacilityClustering {x : X // x ∈ A} F i :=
        ⟨cl.centers.erase c₀, by
          rw [Finset.card_erase_of_mem hc₀]
          have := cl.card_centers_le
          have := Finset.card_pos.mpr ⟨c₀, hc₀⟩
          omega,
          fun x ↦ cl.assign ⟨x.1, hAY x.2⟩,
          fun x ↦ Finset.mem_erase.mpr ⟨hA_ne x, cl.assign_mem ⟨x.1, hAY x.2⟩⟩⟩
      let clB : FacilityClustering {x : X // x ∈ B} F 1 :=
        ⟨{c₀}, by simp, fun _ ↦ c₀, fun _ ↦ Finset.mem_singleton_self c₀⟩
      have hsum :
          clA.cost (W := ℕ) (fun x f ↦ d x.1 f) + clB.cost (W := ℕ) (fun x f ↦ d x.1 f) =
            cl.cost (W := ℕ) (fun x f ↦ d x.1 f) := by
        simp only [FacilityClustering.cost_eq_sum]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x : {x : X // x ∈ Y} ↦ x.1 ∈ A)]
        congr 1
        · refine (Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
            ?_ ?_ ?_ ?_).symm
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun a : {x : X // x ∈ A} ↦ a.1) h)
          · intro a _; exact ⟨⟨a.1, hAY a.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
          · intro x _; rfl
        · refine (Finset.sum_bij
            (fun x hx ↦ ⟨x.1, by
              have hna : x.1 ∉ A := (Finset.mem_filter.mp hx).2
              by_contra hnb
              exact hna (Finset.mem_sdiff.mpr ⟨x.2, hnb⟩)⟩)
            ?_ ?_ ?_ ?_).symm
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Subtype.ext (congrArg (fun a : {x : X // x ∈ B} ↦ a.1) h)
          · intro b _
            refine ⟨⟨b.1, hBY b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
            exact fun ha ↦ (Finset.mem_sdiff.mp ha).2 b.2
          · intro x hx
            have hxb : x.1 ∈ B := by
              have hna : x.1 ∉ A := (Finset.mem_filter.mp hx).2
              by_contra hnb
              exact hna (Finset.mem_sdiff.mpr ⟨x.2, hnb⟩)
            dsimp only [clB]
            rw [← hB_eq ⟨x.1, hxb⟩]
      refine (iInf₂_le A (Finset.mem_powerset.mpr hAY)).trans ?_
      rw [hYA]
      have hleA := facilityOptCost_le d clA
      have hleB := facilityOptCost_le d clB
      calc facilityOptCost d i A + facilityOptCost d 1 B
          ≤ ((clA.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) +
              ((clB.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) := add_le_add hleA hleB
        _ = (((clA.cost (W := ℕ) (fun x f ↦ d x.1 f) +
              clB.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ)) := rfl
        _ = ((cl.cost (W := ℕ) (fun x f ↦ d x.1 f) : ℕ) : WithTop ℕ) := by rw [hsum]

/-- Opening more than `|Y|` facilities never reduces the optimal cost (`main.tex:1097`):
`cost_k(Y) = cost_{min k |Y|}(Y)`. -/
theorem facilityOptCost_eq_min_card {X F : Type*} [DecidableEq F]
    (d : X → F → ℕ) (k : ℕ) (Y : Finset X) :
    facilityOptCost d k Y = facilityOptCost d (min k Y.card) Y := by
  refine le_antisymm ?_ ?_
  · rw [le_facilityOptCost_iff]
    intro cl
    let cl' : FacilityClustering {x : X // x ∈ Y} F k :=
      ⟨cl.centers, cl.card_centers_le.trans (min_le_left _ _), cl.assign, cl.assign_mem⟩
    exact facilityOptCost_le d cl'
  · rw [le_facilityOptCost_iff]
    intro cl
    let C' : Finset F := Finset.univ.image cl.assign
    have hC'sub : C' ⊆ cl.centers :=
      Finset.image_subset_iff.mpr fun x _ ↦ cl.assign_mem x
    have hC'card : C'.card ≤ min k Y.card := by
      refine le_min ((Finset.card_le_card hC'sub).trans cl.card_centers_le) ?_
      exact Finset.card_image_le.trans (by simp)
    let cl' : FacilityClustering {x : X // x ∈ Y} F (min k Y.card) :=
      ⟨C', hC'card, cl.assign, fun x ↦ Finset.mem_image_of_mem cl.assign (Finset.mem_univ x)⟩
    exact facilityOptCost_le d cl'

/-! ### Fast Subset Convolution & Polynomial Embedding (`main.tex:1089-1093`) -/

/-- Exact subset convolution `(f * g)(Y) = ∑_{A ⊆ Y} f(A) · g(Y \ A)` (`main.tex:1091`). -/
@[expose] def subsetConv {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (f g : Finset ι → R) (Y : Finset ι) : R :=
  ∑ A ∈ Y.powerset, f A * g (Y \ A)

/-- Rank-`r` slice of a set function `f`: keeps `f S` when `#S = r` and `0` otherwise. -/
@[expose] def rankedSlice {ι R : Type*} [Zero R] (f : Finset ι → R) (r : ℕ) (S : Finset ι) : R :=
  if S.card = r then f S else 0

/-- Evaluation formula for `rankedSlice`. -/
theorem rankedSlice_apply {ι R : Type*} [Zero R] (f : Finset ι → R) (r : ℕ) (S : Finset ι) :
    rankedSlice f r S = if S.card = r then f S else 0 :=
  rfl

/-- **Ranked Zeta–Pointwise–Möbius Factorization (Björklund–Husfeldt–Koivisto 2007; Cygan et al.
Theorem 10.15; `main.tex:1093`)**:
`subsetMobius (fun S ↦ ∑_{a + b = |Y|} (subsetZeta f_a S) * (subsetZeta g_b S)) Y = (f * g)(Y)`. -/
theorem subsetConv_eq_mobius_zeta {ι R : Type*} [DecidableEq ι] [CommRing R]
    (f g : Finset ι → R) (Y : Finset ι) :
    subsetMobius
      (fun S ↦ ∑ a ∈ Finset.range (Y.card + 1),
        subsetZeta (rankedSlice f a) S * subsetZeta (rankedSlice g (Y.card - a)) S) Y =
      subsetConv f g Y := by
  -- Define the un-transformed union convolution at rank split `(a, b)`.
  let h (a b : ℕ) (T : Finset ι) : R :=
    ∑ A ∈ T.powerset, ∑ B ∈ T.powerset,
      if A ∪ B = T then rankedSlice f a A * rankedSlice g b B else 0
  have hzeta_prod : ∀ a b S,
      subsetZeta (rankedSlice f a) S * subsetZeta (rankedSlice g b) S = subsetZeta (h a b) S := by
    intro a b S
    unfold subsetZeta
    rw [Finset.sum_mul_sum]
    have hfiber :
        ∀ A ∈ S.powerset, ∀ B ∈ S.powerset,
          rankedSlice f a A * rankedSlice g b B =
            ∑ T ∈ S.powerset, if A ∪ B = T then rankedSlice f a A * rankedSlice g b B else 0 := by
      intro A hA B hB
      have hAB : A ∪ B ∈ S.powerset :=
        Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp hA)
          (Finset.mem_powerset.mp hB))
      rw [Finset.sum_ite_eq S.powerset (A ∪ B), ite_eq_left hAB]
    calc ∑ A ∈ S.powerset, ∑ B ∈ S.powerset, rankedSlice f a A * rankedSlice g b B
        = ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
            ∑ T ∈ S.powerset, if A ∪ B = T then rankedSlice f a A * rankedSlice g b B else 0 :=
          Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ hfiber A hA B hB
      _ = ∑ T ∈ S.powerset, ∑ A ∈ S.powerset, ∑ B ∈ S.powerset,
            if A ∪ B = T then rankedSlice f a A * rankedSlice g b B else 0 := by
          conv_lhs => arg 2; ext A; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ T ∈ S.powerset, h a b T := by
          refine Finset.sum_congr rfl fun T hT ↦ ?_
          have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          have hsub : T.powerset ⊆ S.powerset := Finset.powerset_mono.mpr hTS
          dsimp only [h]
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [← Finset.sum_subset hsub]
            intro B _ hBT
            split_ifs with hAB
            · exact False.elim (hBT (Finset.mem_powerset.mpr (hAB ▸ Finset.subset_union_right)))
            · rfl
          · intro A _ hAT
            refine Finset.sum_eq_zero fun B _ ↦ ?_
            split_ifs with hAB
            · exact False.elim (hAT (Finset.mem_powerset.mpr (hAB ▸ Finset.subset_union_left)))
            · rfl
  have hsum_zeta :
      (fun S ↦ ∑ a ∈ Finset.range (Y.card + 1),
          subsetZeta (rankedSlice f a) S * subsetZeta (rankedSlice g (Y.card - a)) S) =
        subsetZeta (fun T ↦ ∑ a ∈ Finset.range (Y.card + 1), h a (Y.card - a) T) := by
    funext S
    simp_rw [hzeta_prod, subsetZeta]
    exact Finset.sum_comm
  rw [hsum_zeta, subsetMobius_subsetZeta]
  -- Simplify `∑ a ≤ |Y|, h a (|Y| - a) Y` to `∑ A ⊆ Y, f A * g (Y \ A)`.
  dsimp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hAY : A ⊆ Y := Finset.mem_powerset.mp hA
  have hAcard : A.card ≤ Y.card := Finset.card_le_card hAY
  have hAmem : A.card ∈ Finset.range (Y.card + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hAcard)
  rw [Finset.sum_eq_single A.card]
  · have hYA_mem : Y \ A ∈ Y.powerset := Finset.mem_powerset.mpr Finset.sdiff_subset
    rw [Finset.sum_eq_single (Y \ A)]
    · have hun : A ∪ (Y \ A) = Y := Finset.union_sdiff_of_subset hAY
      have hcard : (Y \ A).card = Y.card - A.card := Finset.card_sdiff_of_subset hAY
      simp [hun, rankedSlice, hcard]
    · intro B hB hBne
      split_ifs with hun
      · simp only [rankedSlice, ↓reduceIte]
        by_cases hBc : B.card = Y.card - A.card
        · exfalso
          have hdisj : Disjoint A B := by
            have hle := Finset.card_union_add_card_inter A B
            rw [hun, hBc] at hle
            have hinter : (A ∩ B).card = 0 := by omega
            exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter)
          have hBeq : B = Y \ A := by
            rw [← hun, Finset.union_sdiff_cancel_left hdisj]
          exact hBne hBeq
        · simp [hBc]
      · rfl
    · intro hnot; exact False.elim (hnot hYA_mem)
  · intro a _ hane
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs <;> simp [rankedSlice, Ne.symm hane]
  · intro hnot; exact False.elim (hnot hAmem)

/-- Monomial embedding of a `WithTop ℕ`-valued set function into `R[X]`: sends finite `v` to `X^v`
and `⊤` to `0` (`main.tex:1093`, Cygan et al. Theorem 10.17). -/
noncomputable def polyEmbed {ι R : Type*} [Semiring R]
    (f : Finset ι → WithTop ℕ) (S : Finset ι) : R[X] :=
  match f S with
  | ⊤ => 0
  | (v : ℕ) => Polynomial.X ^ v

/-- Value of `polyEmbed` on `⊤`. -/
theorem polyEmbed_top {ι R : Type*} [Semiring R] {f : Finset ι → WithTop ℕ} {S : Finset ι}
    (h : f S = ⊤) : polyEmbed (R := R) f S = 0 := by
  unfold polyEmbed; rw [h]

/-- Value of `polyEmbed` on a finite natural value `v`. -/
theorem polyEmbed_coe {ι R : Type*} [Semiring R] {f : Finset ι → WithTop ℕ} {S : Finset ι}
    {v : ℕ} (h : f S = (v : WithTop ℕ)) : polyEmbed (R := R) f S = Polynomial.X ^ v := by
  unfold polyEmbed; rw [h]; rfl

/-- The degree-`d` coefficient of `subsetConv (polyEmbed f) (polyEmbed g) Y` equals the number of
partitions `A ⊔ (Y \ A) = Y` with `f A + g (Y \ A) = d`, cast to `R`. -/
theorem coeff_subsetConv_polyEmbed {ι R : Type*} [DecidableEq ι] [CommSemiring R]
    (f g : Finset ι → WithTop ℕ) (Y : Finset ι) (d : ℕ) :
    (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff d =
      ((Y.powerset.filter fun A ↦ f A + g (Y \ A) = (d : WithTop ℕ)).card : R) := by
  unfold subsetConv
  rw [Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  unfold polyEmbed
  cases hf : f A with
  | top => simp
  | coe a =>
    cases hg : g (Y \ A) with
    | top => simp
    | coe b =>
      rw [← pow_add, Polynomial.coeff_X_pow]
      have hiff : (a : WithTop ℕ) + (b : WithTop ℕ) = (d : WithTop ℕ) ↔ d = a + b := by
        rw [← Nat.cast_add, Nat.cast_inj, eq_comm]
      by_cases h : d = a + b
      · rw [ite_eq_left h]
        simp [hiff.mpr h]
      · rw [ite_eq_right h]
        simp [mt hiff.mp h]

/-- Degree bound for `polyEmbed`: if every finite value of `f` is at most `M`, then
`natDegree (polyEmbed f S) ≤ M`. -/
theorem natDegree_polyEmbed_le {ι R : Type*} [Semiring R]
    {f : Finset ι → WithTop ℕ} {M : ℕ} (hf : ∀ S (v : ℕ), f S = v → v ≤ M) (S : Finset ι) :
    (polyEmbed (R := R) f S).natDegree ≤ M := by
  unfold polyEmbed
  cases h : f S with
  | top => simp
  | coe v => exact (Polynomial.natDegree_X_pow_le (R := R) v).trans (hf S v h)

/-- Smallest index `d ≤ B` at which `c d ≠ 0`, or `⊤` if `c d = 0` for all `d ≤ B`. -/
noncomputable def minNonzeroCoeff {R : Type*} [Zero R] (B : ℕ) (c : ℕ → R) : WithTop ℕ := by
  classical
  exact match (List.range (B + 1)).find? (fun d ↦ decide (c d ≠ 0)) with
  | none => ⊤
  | some d => (d : WithTop ℕ)

/-- Computable characterization of `minNonzeroCoeff` over any ring with decidable equality. -/
theorem minNonzeroCoeff_eq_find? {R : Type*} [Zero R] [DecidableEq R] (B : ℕ) (c : ℕ → R) :
    minNonzeroCoeff B c =
      match (List.range (B + 1)).find? (fun d ↦ decide (c d ≠ 0)) with
      | none => ⊤
      | some d => (d : WithTop ℕ) := by
  unfold minNonzeroCoeff
  congr 1
  exact List.find?_congr fun d _ ↦ by by_cases h : c d = 0 <;> simp [h]

/-- General cutoff version of `minSumConv_eq_minNonzeroCoeff_subsetConv`: whenever every finite
partition sum `f A + g (Y \ A)` over `A ⊆ Y` is at most `B`, `minNonzeroCoeff B` recovers
`minSumConv f g Y` exactly. -/
theorem minSumConv_eq_minNonzeroCoeff_subsetConv_of_le {ι R : Type*} [DecidableEq ι]
    [CommRing R] [CharZero R]
    {f g : Finset ι → WithTop ℕ} {B : ℕ} (Y : Finset ι)
    (hB : ∀ A ∈ Y.powerset, ∀ a b : ℕ, f A = a → g (Y \ A) = b → a + b ≤ B) :
    minSumConv f g Y =
      minNonzeroCoeff B (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff := by
  classical
  have hnz : ∀ d : ℕ,
      (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff d ≠ 0 ↔
        ∃ A ∈ Y.powerset, f A + g (Y \ A) = (d : WithTop ℕ) := by
    intro d
    rw [coeff_subsetConv_polyEmbed, Nat.cast_ne_zero, Finset.card_ne_zero,
      Finset.filter_nonempty_iff]
  unfold minNonzeroCoeff
  cases hfind : (List.range (B + 1)).find? (fun d ↦
      decide ((subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff d ≠ 0)) with
  | none =>
    rw [eq_top_iff, minSumConv, le_iInf₂_iff]
    intro A hA
    cases hfa : f A with
    | top => simp
    | coe a =>
      cases hgb : g (Y \ A) with
      | top => simp
      | coe b =>
        exfalso
        have hle : a + b ≤ B := hB A hA a b hfa hgb
        have hmem : a + b ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
        have hfalse := List.find?_eq_none.mp hfind (a + b) hmem
        have hne : (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff (a + b) ≠ 0 :=
          (hnz (a + b)).mpr ⟨A, hA, by rw [hfa, hgb]; rfl⟩
        simp [hne] at hfalse
  | some d =>
    dsimp only
    have hd_spec := List.find?_some hfind
    have hd_mem : d ∈ List.range (B + 1) := List.mem_of_find?_eq_some hfind
    obtain ⟨A₀, hA₀, hA₀_eq⟩ := (hnz d).mp (of_decide_eq_true hd_spec)
    refine le_antisymm ?_ ?_
    · exact (iInf₂_le A₀ hA₀).trans_eq hA₀_eq
    · rw [minSumConv, le_iInf₂_iff]
      intro A hA
      cases hfa : f A with
      | top => simp
      | coe a =>
        cases hgb : g (Y \ A) with
        | top => simp
        | coe b =>
          rw [← WithTop.coe_add]
          refine WithTop.coe_le_coe.mpr ?_
          by_contra hlt
          simp only [Nat.cast_id, not_le] at hlt
          have hd_lt : d < B + 1 := List.mem_range.mp hd_mem
          have hbefore := List.find?_eq_some_iff_getElem.mp hfind
          obtain ⟨hdec_d, idx, hidx_lt, hget_idx, hmin⟩ := hbefore
          have hidx_eq : idx = d := by simpa [List.getElem_range] using hget_idx
          have hfalse := hmin (a + b) (by omega)
          simp only [List.getElem_range] at hfalse
          have hne :
              (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff (a + b) ≠ 0 :=
            (hnz (a + b)).mpr ⟨A, hA, by rw [hfa, hgb]; rfl⟩
          simp [hne] at hfalse

/-- **Min-Sum Subset Convolution via Polynomial Embedding (Cygan et al. Theorem 10.17;
`main.tex:1093`)**: over any characteristic-zero commutative ring `R`, if all finite values of `f`
and `g` are at most `M`, then `minNonzeroCoeff (2 * M)` applied to the coefficients of
`subsetConv (polyEmbed f) (polyEmbed g) Y` recovers `minSumConv f g Y` exactly. -/
theorem minSumConv_eq_minNonzeroCoeff_subsetConv {ι R : Type*} [DecidableEq ι]
    [CommRing R] [CharZero R]
    {f g : Finset ι → WithTop ℕ} {M : ℕ}
    (hf : ∀ S (v : ℕ), f S = v → v ≤ M) (hg : ∀ S (v : ℕ), g S = v → v ≤ M)
    (Y : Finset ι) :
    minSumConv f g Y =
      minNonzeroCoeff (2 * M)
        (subsetConv (polyEmbed (R := R) f) (polyEmbed (R := R) g) Y).coeff :=
  minSumConv_eq_minNonzeroCoeff_subsetConv_of_le Y fun A _ a b hfa hgb ↦ by
    have := hf A a hfa
    have := hg (Y \ A) b hgb
    omega

/-! ### Proposition 2: Arithmetic-Query Fast Subset Convolution via FFT (`main.tex:1094-1096`) -/

/-- One Yates coordinate pass in `FreeM (ArithQuery α)` over a table of `2 ^ n` coefficient vectors
of length `L` (adding when `isZeta = true`, subtracting when `isZeta = false`). -/
@[expose] def yatesVecPassQuery {α : Type} (n L : ℕ) (isZeta : Bool) (i : Fin n)
    (t : Fin (2 ^ n) → Fin L → α) : FreeM (ArithQuery α) (Fin (2 ^ n) → Fin L → α) := do
  let vec ← List.Vector.mOfFn fun mask : Fin (2 ^ n) ↦
    if (mask : ℕ).testBit i then do
      let other : Fin (2 ^ n) :=
        ⟨(mask : ℕ) ^^^ 2 ^ (i : ℕ),
          Nat.xor_lt_two_pow mask.isLt (Nat.pow_lt_pow_right (by norm_num) i.isLt)⟩
      let row ← List.Vector.mOfFn fun j : Fin L ↦
        if isZeta then doAdd (t mask j) (t other j)
        else doSub (t mask j) (t other j)
      pure row.get
    else
      pure (t mask)
  pure vec.get

/-- Iterated `l.length` Yates coordinate passes in `FreeM (ArithQuery α)`. -/
@[expose] def yatesVecFoldQuery {α : Type} (n L : ℕ) (isZeta : Bool) :
    List (Fin n) → (Fin (2 ^ n) → Fin L → α) → FreeM (ArithQuery α) (Fin (2 ^ n) → Fin L → α)
  | [], t => pure t
  | i :: rest, t => do
    let t' ← yatesVecPassQuery n L isZeta i t
    yatesVecFoldQuery n L isZeta rest t'

/-- Full Yates transform (`zeta` when `isZeta = true`, `mobius` when `isZeta = false`) in
`FreeM (ArithQuery α)`. -/
@[expose] def yatesVecQuery {α : Type} (n L : ℕ) (isZeta : Bool)
    (t : Fin (2 ^ n) → Fin L → α) : FreeM (ArithQuery α) (Fin (2 ^ n) → Fin L → α) :=
  yatesVecFoldQuery n L isZeta (List.finRange n) t

private theorem eval_yatesVecPassQuery {α : Type} [CommRing α] (n L : ℕ) (isZeta : Bool)
    (i : Fin n) (t : Fin (2 ^ n) → Fin L → α)
    (F : Finset (Fin n) → Fin L → α)
    (hF : ∀ (mask : Fin (2 ^ n)) (j : Fin L), t mask j = F (Yates.maskSet n mask) j) :
    ∀ (mask : Fin (2 ^ n)) (j : Fin L),
      ((yatesVecPassQuery n L isZeta i t).eval honest) mask j =
        yatesPass (if isZeta then (1 : ℤ) else -1) i (fun S ↦ F S j) (Yates.maskSet n mask) := by
  intro mask j
  simp only [yatesVecPassQuery, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
    List.Vector.get_ofFn]
  by_cases hbit : (mask : ℕ).testBit i = true
  · have hmem : i ∈ Yates.maskSet n mask := Yates.mem_maskSet.mpr hbit
    simp only [hbit, ↓reduceIte, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
      List.Vector.get_ofFn, yatesPass, hmem]
    cases isZeta
    · simp only [Bool.false_eq_true, ↓reduceIte, doSub, FreeM.eval_lift, honest, hF,
        Yates.maskSet_xor_two_pow hbit, neg_one_zsmul, sub_eq_add_neg]
    · simp only [↓reduceIte, doAdd, FreeM.eval_lift, honest, hF,
        Yates.maskSet_xor_two_pow hbit, one_zsmul]
  · have hnmem : i ∉ Yates.maskSet n mask := by rwa [Yates.mem_maskSet]
    have hbf : (mask : ℕ).testBit i = false := Bool.eq_false_iff.mpr hbit
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, yatesPass, hnmem, hF]

private theorem eval_yatesVecFoldQuery {α : Type} [CommRing α] (n L : ℕ) (isZeta : Bool)
    (l : List (Fin n)) (t : Fin (2 ^ n) → Fin L → α)
    (F : Finset (Fin n) → Fin L → α)
    (hF : ∀ (mask : Fin (2 ^ n)) (j : Fin L), t mask j = F (Yates.maskSet n mask) j) :
    ∀ (mask : Fin (2 ^ n)) (j : Fin L),
      ((yatesVecFoldQuery n L isZeta l t).eval honest) mask j =
        yatesTransform (if isZeta then (1 : ℤ) else -1) l
          (fun S ↦ F S j) (Yates.maskSet n mask) := by
  induction l generalizing t F with
  | nil =>
    intro mask j
    simpa [yatesVecFoldQuery, yatesTransform] using hF mask j
  | cons i rest ih =>
    intro mask j
    simp only [yatesVecFoldQuery, FreeM.eval_bind, yatesTransform_cons]
    exact ih _ (fun S j' ↦ yatesPass (if isZeta then (1 : ℤ) else -1) i (fun T ↦ F T j') S)
      (eval_yatesVecPassQuery n L isZeta i t F hF) mask j

private theorem countQueries_yatesVecPassQuery_le {α : Type}
    (oracle : {ι : Type} → ArithQuery α ι → ι) (n L : ℕ) (isZeta : Bool) (i : Fin n)
    (t : Fin (2 ^ n) → Fin L → α) :
    (yatesVecPassQuery n L isZeta i t).countQueries oracle ≤ 2 ^ n * L := by
  rw [ArithQuery.countQueries_eq_cost_weight_one]
  simp only [yatesVecPassQuery, FreeM.cost_bind, FreeM.cost_pure, FreeM.cost_mOfFn, add_zero]
  calc _ ≤ ∑ _mask : Fin (2 ^ n), L := by
        refine Finset.sum_le_sum fun mask _ ↦ ?_
        by_cases hbit : (mask : ℕ).testBit i = true
        · simp only [hbit, ↓reduceIte, FreeM.cost_bind, FreeM.cost_pure, add_zero, FreeM.cost_mOfFn]
          cases isZeta <;> simp [doAdd, doSub, FreeM.cost_lift, weight]
        · simp [hbit]
    _ = 2 ^ n * L := by simp

private theorem countQueries_yatesVecFoldQuery_le {α : Type}
    (oracle : {ι : Type} → ArithQuery α ι → ι) (n L : ℕ) (isZeta : Bool)
    (l : List (Fin n)) (t : Fin (2 ^ n) → Fin L → α) :
    (yatesVecFoldQuery n L isZeta l t).countQueries oracle ≤ l.length * (2 ^ n * L) := by
  induction l generalizing t with
  | nil => simp [yatesVecFoldQuery, ArithQuery.countQueries_eq_cost_weight_one]
  | cons i rest ih =>
    simp only [yatesVecFoldQuery, ArithQuery.countQueries_eq_cost_weight_one, FreeM.cost_bind,
      List.length_cons]
    have h1 := countQueries_yatesVecPassQuery_le oracle n L isZeta i t
    have h2 := ih ((yatesVecPassQuery n L isZeta i t).eval oracle)
    rw [ArithQuery.countQueries_eq_cost_weight_one] at h1 h2
    calc _ ≤ 2 ^ n * L + rest.length * (2 ^ n * L) := Nat.add_le_add h1 h2
      _ = (rest.length + 1) * (2 ^ n * L) := by ring

/-- Vector addition of two length-`L` vectors in `FreeM (ArithQuery α)`. -/
@[expose] def vecAddQuery {α : Type} {L : ℕ} (a b : Fin L → α) :
    FreeM (ArithQuery α) (Fin L → α) := do
  let v ← List.Vector.mOfFn fun j : Fin L ↦ doAdd (a j) (b j)
  pure v.get

private theorem eval_vecAddQuery {α : Type} [CommRing α] {L : ℕ} (a b : Fin L → α) :
    (vecAddQuery a b).eval honest = fun j ↦ a j + b j := by
  funext j
  simp [vecAddQuery, doAdd, honest]

private theorem countQueries_vecAddQuery {α : Type}
    (oracle : {ι : Type} → ArithQuery α ι → ι) {L : ℕ} (a b : Fin L → α) :
    (vecAddQuery a b).countQueries oracle = L := by
  rw [ArithQuery.countQueries_eq_cost_weight_one]
  simp [vecAddQuery, doAdd, FreeM.cost_lift, weight]

/-- Sum of `m` length-`L` vectors in `FreeM (ArithQuery α)` using `(m - 1) * L` additions. -/
@[expose] def sumVecQuery {α : Type} [Zero α] {L : ℕ} :
    (m : ℕ) → (Fin m → Fin L → α) → FreeM (ArithQuery α) (Fin L → α)
  | 0, _ => pure (fun _ ↦ 0)
  | 1, f => pure (f 0)
  | m + 2, f => do
    let rest ← sumVecQuery (m + 1) (fun i ↦ f i.castSucc)
    vecAddQuery rest (f (Fin.last (m + 1)))

private theorem eval_sumVecQuery {α : Type} [CommRing α] {L : ℕ} :
    ∀ (m : ℕ) (f : Fin m → Fin L → α),
      (sumVecQuery m f).eval honest = fun j ↦ ∑ i : Fin m, f i j
  | 0, f => by funext j; simp [sumVecQuery]
  | 1, f => by funext j; simp [sumVecQuery]
  | m + 2, f => by
    funext j
    simp only [sumVecQuery, FreeM.eval_bind, eval_sumVecQuery (m + 1), eval_vecAddQuery]
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_castSucc (n := m)]

private theorem countQueries_sumVecQuery_le {α : Type} [Zero α]
    (oracle : {ι : Type} → ArithQuery α ι → ι) {L : ℕ} :
    ∀ (m : ℕ) (f : Fin m → Fin L → α), (sumVecQuery m f).countQueries oracle ≤ m * L
  | 0, _ => by simp [sumVecQuery, ArithQuery.countQueries_eq_cost_weight_one]
  | 1, _ => by simp [sumVecQuery, ArithQuery.countQueries_eq_cost_weight_one]
  | m + 2, f => by
    simp only [sumVecQuery, ArithQuery.countQueries_eq_cost_weight_one, FreeM.cost_bind]
    have h1 := countQueries_sumVecQuery_le oracle (m + 1) (fun i ↦ f i.castSucc)
    have h2 := countQueries_vecAddQuery oracle
      ((sumVecQuery (m + 1) (fun i ↦ f i.castSucc)).eval oracle) (f (Fin.last (m + 1)))
    rw [ArithQuery.countQueries_eq_cost_weight_one] at h1 h2
    calc _ ≤ (m + 1) * L + L := Nat.add_le_add h1 h2.le
      _ = (m + 2) * L := by ring

/-- **Arithmetic-query fast polynomial subset convolution (`lem:subset-conv`,
`main.tex:1094-1096`)**: given ranked coefficient tables `fTab, gTab`, computes the ranked Zeta
transforms, pointwise FFT polynomial convolutions (`Cslib.Query.fftMul`), and ranked Möbius
transforms, returning for every mask `S` the coefficient vector of `subsetConv f g S`. -/
@[expose] def rankedSubsetConvFFTQuery {α : Type} [Zero α] [One α]
    (n k : ℕ) (ω nInv : α)
    (fTab gTab : Fin (n + 1) → Fin (2 ^ n) → Fin (2 ^ (k + 1)) → α) :
    FreeM (ArithQuery α) (Fin (2 ^ n) → Fin (2 ^ (k + 1)) → α) := do
  let fHat ← List.Vector.mOfFn fun r : Fin (n + 1) ↦
    yatesVecQuery n (2 ^ (k + 1)) true (fTab r)
  let gHat ← List.Vector.mOfFn fun r : Fin (n + 1) ↦
    yatesVecQuery n (2 ^ (k + 1)) true (gTab r)
  let hHat ← List.Vector.mOfFn fun r : Fin (n + 1) ↦ do
    let maskVec ← List.Vector.mOfFn fun mask : Fin (2 ^ n) ↦ do
      let prods ← List.Vector.mOfFn fun a : Fin (r.1 + 1) ↦
        fftMul k ω nInv
          (fHat.get ⟨a.1, by omega⟩ mask)
          (gHat.get ⟨r.1 - a.1, by omega⟩ mask)
      sumVecQuery (r.1 + 1) prods.get
    pure maskVec.get
  let hOut ← List.Vector.mOfFn fun r : Fin (n + 1) ↦
    yatesVecQuery n (2 ^ (k + 1)) false (hHat.get r)
  pure fun mask ↦
    hOut.get ⟨(Yates.maskSet n mask).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩ mask

/-- **Correctness of `rankedSubsetConvFFTQuery`**: under the honest oracle with `ω ^ (2 ^ k) = -1`,
`nInv * 2 ^ (k + 1) = 1`, and `2 * M < 2 ^ (k + 1)`, evaluating `rankedSubsetConvFFTQuery` on the
monomial embeddings of `f` and `g` returns the exact coefficients of
`subsetConv (polyEmbed f) (polyEmbed g)` for every subset of `Fin n`. -/
theorem eval_rankedSubsetConvFFTQuery_polyEmbed {α : Type} [CommRing α]
    {n k M : ℕ} {ω nInv : α}
    (hω : ω ^ 2 ^ k = -1) (hn : nInv * 2 ^ (k + 1) = 1) (h2M : 2 * M < 2 ^ (k + 1))
    {f g : Finset (Fin n) → WithTop ℕ}
    (hf : ∀ S (v : ℕ), f S = v → v ≤ M) (hg : ∀ S (v : ℕ), g S = v → v ≤ M)
    (mask : Fin (2 ^ n)) (j : Fin (2 ^ (k + 1))) :
    (rankedSubsetConvFFTQuery n k ω nInv
      (fun r m d ↦ (rankedSlice (polyEmbed (R := α) f) r.1 (Yates.maskSet n m)).coeff d.1)
      (fun r m d ↦ (rankedSlice (polyEmbed (R := α) g) r.1 (Yates.maskSet n m)).coeff d.1)).eval
        honest mask j =
      (subsetConv (polyEmbed (R := α) f) (polyEmbed (R := α) g)
        (Yates.maskSet n mask)).coeff j.1 := by
  let fP : Finset (Fin n) → α[X] := polyEmbed (R := α) f
  let gP : Finset (Fin n) → α[X] := polyEmbed (R := α) g
  have hfin_nodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hfin_sub : ∀ S : Finset (Fin n), S ⊆ (List.finRange n).toFinset := fun S x _ ↦
    List.mem_toFinset.mpr (List.mem_finRange x)
  have hzeta_f : ∀ (r : Fin (n + 1)) (m : Fin (2 ^ n)) (d : Fin (2 ^ (k + 1))),
      ((yatesVecQuery n (2 ^ (k + 1)) true
        (fun m' d' ↦ (rankedSlice fP r.1 (Yates.maskSet n m')).coeff d'.1)).eval honest) m d =
        (subsetZeta (rankedSlice fP r.1) (Yates.maskSet n m)).coeff d.1 := by
    intro r m d
    rw [yatesVecQuery, eval_yatesVecFoldQuery n (2 ^ (k + 1)) true (List.finRange n) _
      (fun S d' ↦ (rankedSlice fP r.1 S).coeff d'.1) (fun _ _ ↦ rfl) m d]
    simp only [↓reduceIte, yatesTransform_apply_of_subset _ hfin_nodup _ (hfin_sub _),
      one_pow, one_zsmul, subsetZeta, Polynomial.finsetSum_coeff]
  have hzeta_g : ∀ (r : Fin (n + 1)) (m : Fin (2 ^ n)) (d : Fin (2 ^ (k + 1))),
      ((yatesVecQuery n (2 ^ (k + 1)) true
        (fun m' d' ↦ (rankedSlice gP r.1 (Yates.maskSet n m')).coeff d'.1)).eval honest) m d =
        (subsetZeta (rankedSlice gP r.1) (Yates.maskSet n m)).coeff d.1 := by
    intro r m d
    rw [yatesVecQuery, eval_yatesVecFoldQuery n (2 ^ (k + 1)) true (List.finRange n) _
      (fun S d' ↦ (rankedSlice gP r.1 S).coeff d'.1) (fun _ _ ↦ rfl) m d]
    simp only [↓reduceIte, yatesTransform_apply_of_subset _ hfin_nodup _ (hfin_sub _),
      one_pow, one_zsmul, subsetZeta, Polynomial.finsetSum_coeff]
  have hdeg_f : ∀ r S, (subsetZeta (rankedSlice fP r) S).natDegree ≤ M := by
    intro r S
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ ↦ ?_
    unfold rankedSlice
    split_ifs
    · exact natDegree_polyEmbed_le hf T
    · simp
  have hdeg_g : ∀ r S, (subsetZeta (rankedSlice gP r) S).natDegree ≤ M := by
    intro r S
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun T _ ↦ ?_
    unfold rankedSlice
    split_ifs
    · exact natDegree_polyEmbed_le hg T
    · simp
  -- Evaluate `rankedSubsetConvFFTQuery`.
  simp only [rankedSubsetConvFFTQuery, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
    List.Vector.get_ofFn]
  set r₀ : Fin (n + 1) :=
    ⟨(Yates.maskSet n mask).card,
      Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  have hH : ∀ (m : Fin (2 ^ n)) (d : Fin (2 ^ (k + 1))),
      ((List.Vector.ofFn fun m' : Fin (2 ^ n) ↦
        (sumVecQuery (r₀.1 + 1)
          (List.Vector.ofFn fun a : Fin (r₀.1 + 1) ↦
            (fftMul k ω nInv
              ((yatesVecQuery n (2 ^ (k + 1)) true
                (fun m'' d' ↦
                  (rankedSlice fP a.1 (Yates.maskSet n m'')).coeff d'.1)).eval honest m')
              ((yatesVecQuery n (2 ^ (k + 1)) true
                (fun m'' d' ↦ (rankedSlice gP (r₀.1 - a.1) (Yates.maskSet n m'')).coeff d'.1)).eval
                  honest m')).eval honest).get).eval honest).get m) d =
      (∑ a ∈ Finset.range (r₀.1 + 1),
        subsetZeta (rankedSlice fP a) (Yates.maskSet n m) *
          subsetZeta (rankedSlice gP (r₀.1 - a)) (Yates.maskSet n m)).coeff d.1 := by
    intro m d
    rw [List.Vector.get_ofFn, eval_sumVecQuery, Polynomial.finsetSum_coeff,
      ← Fin.sum_univ_eq_sum_range
        (fun a ↦ (subsetZeta (rankedSlice fP a) (Yates.maskSet n m) *
          subsetZeta (rankedSlice gP (r₀.1 - a)) (Yates.maskSet n m)).coeff d.1)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [List.Vector.get_ofFn]
    have hfa : (yatesVecQuery n (2 ^ (k + 1)) true
        (fun m' d' ↦ (rankedSlice fP a.1 (Yates.maskSet n m')).coeff d'.1)).eval honest m =
        fun d' : Fin (2 ^ (k + 1)) ↦
          (subsetZeta (rankedSlice fP a.1) (Yates.maskSet n m)).coeff d'.1 :=
      funext (hzeta_f ⟨a.1, by omega⟩ m)
    have hgb : (yatesVecQuery n (2 ^ (k + 1)) true
        (fun m' d' ↦ (rankedSlice gP (r₀.1 - a.1) (Yates.maskSet n m')).coeff d'.1)).eval honest m =
        fun d' : Fin (2 ^ (k + 1)) ↦
          (subsetZeta (rankedSlice gP (r₀.1 - a.1)) (Yates.maskSet n m)).coeff d'.1 :=
      funext (hzeta_g ⟨r₀.1 - a.1, by omega⟩ m)
    rw [hfa, hgb]
    have hdeg : (subsetZeta (rankedSlice fP a.1) (Yates.maskSet n m)).natDegree +
        (subsetZeta (rankedSlice gP (r₀.1 - a.1)) (Yates.maskSet n m)).natDegree <
        2 ^ (k + 1) := by
      have := hdeg_f a.1 (Yates.maskSet n m)
      have := hdeg_g (r₀.1 - a.1) (Yates.maskSet n m)
      omega
    exact congrFun (eval_fftMul_coeff hω hn hdeg) d
  rw [yatesVecQuery, eval_yatesVecFoldQuery n (2 ^ (k + 1)) false (List.finRange n) _
    (fun S d' ↦ (∑ a ∈ Finset.range (r₀.1 + 1),
      subsetZeta (rankedSlice fP a) S * subsetZeta (rankedSlice gP (r₀.1 - a)) S).coeff d'.1)
    hH mask j]
  simp only [Bool.false_eq_true, ↓reduceIte,
    yatesTransform_neg_one_apply hfin_nodup _ (hfin_sub _), subsetMobius]
  rw [← subsetConv_eq_mobius_zeta fP gP (Yates.maskSet n mask), subsetMobius,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [zsmul_eq_mul, zsmul_eq_mul, ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]

/-- **Query complexity of `rankedSubsetConvFFTQuery`**: under EVERY oracle, makes at most
`12 * 2 ^ n * (n + 1) ^ 2 * 2 ^ (k + 1) * (k + 1)` arithmetic queries. -/
theorem countQueries_rankedSubsetConvFFTQuery_le {α : Type} [Zero α] [One α]
    (oracle : {ι : Type} → ArithQuery α ι → ι) (n k : ℕ) (ω nInv : α)
    (fTab gTab : Fin (n + 1) → Fin (2 ^ n) → Fin (2 ^ (k + 1)) → α) :
    (rankedSubsetConvFFTQuery n k ω nInv fTab gTab).countQueries oracle ≤
      12 * 2 ^ n * (n + 1) ^ 2 * 2 ^ (k + 1) * (k + 1) := by
  let L := 2 ^ (k + 1)
  rw [ArithQuery.countQueries_eq_cost_weight_one]
  simp only [rankedSubsetConvFFTQuery, FreeM.cost_bind, FreeM.cost_pure, FreeM.cost_mOfFn, add_zero]
  have hyates : ∀ (isZeta : Bool) (t : Fin (2 ^ n) → Fin (2 ^ (k + 1)) → α),
      (yatesVecQuery n (2 ^ (k + 1)) isZeta t).cost oracle (weight 1 1) ≤ n * (2 ^ n * L) := by
    intro isZeta t
    have h := countQueries_yatesVecFoldQuery_le oracle n (2 ^ (k + 1)) isZeta (List.finRange n) t
    rw [ArithQuery.countQueries_eq_cost_weight_one, List.length_finRange] at h
    exact h
  have htot :
      (n + 1) * (n * (2 ^ n * L)) +
        ((n + 1) * (n * (2 ^ n * L)) +
          ((n + 1) * (2 ^ n * ((n + 1) * (7 * L * (k + 1)) + (n + 1) * L)) +
            (n + 1) * (n * (2 ^ n * L)))) ≤
      12 * 2 ^ n * (n + 1) ^ 2 * L * (k + 1) := by
    have h1 : n ≤ n + 1 := Nat.le_succ n
    have h2 : 1 ≤ k + 1 := Nat.succ_pos k
    have h3 : (n + 1) * n ≤ (n + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ h1
    have h4 : (n + 1) * (n * (2 ^ n * L)) ≤ 2 ^ n * (n + 1) ^ 2 * L * (k + 1) := by
      calc (n + 1) * (n * (2 ^ n * L))
          = 2 ^ n * ((n + 1) * n) * L * 1 := by ring
        _ ≤ 2 ^ n * (n + 1) ^ 2 * L * (k + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right L (Nat.mul_le_mul_left _ h3)) h2
    have h5 : (n + 1) * (2 ^ n * ((n + 1) * L)) ≤ 2 ^ n * (n + 1) ^ 2 * L * (k + 1) := by
      calc (n + 1) * (2 ^ n * ((n + 1) * L))
          = 2 ^ n * (n + 1) ^ 2 * L * 1 := by ring
        _ ≤ 2 ^ n * (n + 1) ^ 2 * L * (k + 1) := Nat.mul_le_mul_left _ h2
    have h6 : (n + 1) * (2 ^ n * ((n + 1) * (7 * L * (k + 1)))) =
        7 * (2 ^ n * (n + 1) ^ 2 * L * (k + 1)) := by ring
    have h7 : (n + 1) * (2 ^ n * ((n + 1) * (7 * L * (k + 1)) + (n + 1) * L)) =
        (n + 1) * (2 ^ n * ((n + 1) * (7 * L * (k + 1)))) +
          (n + 1) * (2 ^ n * ((n + 1) * L)) := by ring
    have h8 : 12 * 2 ^ n * (n + 1) ^ 2 * L * (k + 1) =
        12 * (2 ^ n * (n + 1) ^ 2 * L * (k + 1)) := by ring
    rw [h7, h6, h8]
    omega
  refine (Nat.add_le_add ?_ (Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_))).trans htot
  · exact (Finset.sum_le_sum fun r _ ↦ hyates true (fTab r)).trans (by simp)
  · exact (Finset.sum_le_sum fun r _ ↦ hyates true (gTab r)).trans (by simp)
  · have hmul : ∀ r : Fin (n + 1),
        (∑ mask : Fin (2 ^ n),
          ((∑ a : Fin (r.1 + 1),
            (fftMul k ω nInv
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                  ⟨r.1 - a.1, by omega⟩ mask)).cost oracle (weight 1 1)) +
          (sumVecQuery (r.1 + 1)
            (FreeM.eval oracle (List.Vector.mOfFn fun a : Fin (r.1 + 1) ↦
              fftMul k ω nInv
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                    ⟨r.1 - a.1, by omega⟩ mask))).get).cost oracle (weight 1 1))) ≤
          2 ^ n * ((n + 1) * (7 * L * (k + 1)) + (n + 1) * L) := by
      intro r
      have hmask : ∀ mask : Fin (2 ^ n),
          (∑ a : Fin (r.1 + 1),
            (fftMul k ω nInv
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                  ⟨r.1 - a.1, by omega⟩ mask)).cost oracle (weight 1 1)) +
          (sumVecQuery (r.1 + 1)
            (FreeM.eval oracle (List.Vector.mOfFn fun a : Fin (r.1 + 1) ↦
              fftMul k ω nInv
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                    ⟨r.1 - a.1, by omega⟩ mask))).get).cost oracle (weight 1 1) ≤
            (n + 1) * (7 * L * (k + 1)) + (n + 1) * L := by
        intro mask
        refine Nat.add_le_add ?_ ?_
        · have ha : ∀ a : Fin (r.1 + 1),
              (fftMul k ω nInv
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                    ⟨r.1 - a.1, by omega⟩ mask)).cost oracle (weight 1 1) ≤ 7 * L * (k + 1) := by
            intro a
            have hc := countQueries_fftMul_le oracle k ω nInv
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
              ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get ⟨r.1 - a.1, by omega⟩ mask)
            rw [ArithQuery.countQueries_eq_cost_weight_one, Nat.log_pow one_lt_two] at hc
            exact hc
          exact ((Finset.sum_le_sum fun a _ ↦ ha a).trans (by simp)).trans
            (Nat.mul_le_mul_right (7 * L * (k + 1)) (by omega : r.1 + 1 ≤ n + 1))
        · have hc := countQueries_sumVecQuery_le oracle (r.1 + 1)
            (FreeM.eval oracle (List.Vector.mOfFn fun a : Fin (r.1 + 1) ↦
              fftMul k ω nInv
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (fTab r'))).get ⟨a.1, by omega⟩ mask)
                ((FreeM.eval oracle (List.Vector.mOfFn fun r' ↦
                  yatesVecQuery n (2 ^ (k + 1)) true (gTab r'))).get
                    ⟨r.1 - a.1, by omega⟩ mask))).get
          rw [ArithQuery.countQueries_eq_cost_weight_one] at hc
          exact hc.trans (Nat.mul_le_mul_right L (by omega))
      exact (Finset.sum_le_sum fun mask _ ↦ hmask mask).trans (by simp)
    exact (Finset.sum_le_sum fun r _ ↦ hmul r).trans (by simp)
  · exact (Finset.sum_le_sum fun r _ ↦ hyates false _).trans (by simp)

/-- Primitive `2 ^ (k + 1)`-th root of unity in `ℂ`: satisfies `ω ^ (2 ^ k) = -1`. -/
noncomputable def complexRootPow2 (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (2 ^ k : ℂ))

theorem complexRootPow2_pow (k : ℕ) : (complexRootPow2 k) ^ (2 ^ k) = -1 := by
  unfold complexRootPow2
  rw [← Complex.exp_nat_mul]
  have hne : ((2 : ℂ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have hsimp : ((2 ^ k : ℕ) : ℂ) * (↑Real.pi * Complex.I / (2 ^ k : ℂ)) = ↑Real.pi * Complex.I := by
    push_cast
    exact mul_div_cancel₀ _ hne
  rw [hsimp, Complex.exp_pi_mul_I]

theorem complexTwoPowInv_mul (k : ℕ) : (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹) * (2 ^ (k + 1) : ℂ) = 1 := by
  have hne : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
  push_cast
  exact inv_mul_cancel₀ hne

/-- **Proposition 2 (`lem:subset-conv`, `main.tex:1094-1096`)**: Given all `2 ^ n` values of
`cost_i` and `cost_1` (bounded by `M = n * D`), there is an explicit arithmetic-query program over
`ℂ` (using ranked Yates transforms and FFT polynomial multiplication) that computes all `2 ^ n`
values of `cost_{i+1} = cost_i ⊕ cost_1` (extracted via `minNonzeroCoeff (2 * M)`) using at most
`96 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Nat.log 2 (2 * M + 1) + 2)` arithmetic operations. -/
theorem prop_subset_conv_fft_complex {n M : ℕ}
    (f g : Finset (Fin n) → WithTop ℕ)
    (hf : ∀ S (v : ℕ), f S = v → v ≤ M) (hg : ∀ S (v : ℕ), g S = v → v ≤ M) :
    ∃ (k : ℕ) (prog : FreeM (ArithQuery ℂ) (Fin (2 ^ n) → Fin (2 ^ (k + 1)) → ℂ)),
      2 * M < 2 ^ (k + 1) ∧
      (∀ Y : Finset (Fin n),
        minNonzeroCoeff (2 * M)
          (fun d ↦ if hd : d < 2 ^ (k + 1) then prog.eval honest (Yates.maskIndex Y) ⟨d, hd⟩
            else 0) = minSumConv f g Y) ∧
      (∀ oracle, prog.countQueries oracle ≤
        96 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Nat.log 2 (2 * M + 1) + 2)) := by
  let k : ℕ := Nat.log 2 (2 * M + 1)
  have h2M : 2 * M < 2 ^ (k + 1) := by
    have hlt : 2 * M + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two (2 * M + 1)
    omega
  have h2k_le : 2 ^ (k + 1) ≤ 8 * (M + 1) := by
    have hle : 2 ^ k ≤ 2 * M + 1 := Nat.pow_log_le_self 2 (by omega)
    rw [pow_succ]
    omega
  let fTab : Fin (n + 1) → Fin (2 ^ n) → Fin (2 ^ (k + 1)) → ℂ :=
    fun r m d ↦ (rankedSlice (polyEmbed (R := ℂ) f) r.1 (Yates.maskSet n m)).coeff d.1
  let gTab : Fin (n + 1) → Fin (2 ^ n) → Fin (2 ^ (k + 1)) → ℂ :=
    fun r m d ↦ (rankedSlice (polyEmbed (R := ℂ) g) r.1 (Yates.maskSet n m)).coeff d.1
  let prog := rankedSubsetConvFFTQuery n k (complexRootPow2 k) (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹)
    fTab gTab
  refine ⟨k, prog, h2M, ?_, ?_⟩
  · intro Y
    rw [minSumConv_eq_minNonzeroCoeff_subsetConv (R := ℂ) hf hg Y]
    unfold minNonzeroCoeff
    have hcongr :
        (List.range (2 * M + 1)).find?
          (fun d ↦ decide ((if hd : d < 2 ^ (k + 1) then
            prog.eval honest (Yates.maskIndex Y) ⟨d, hd⟩ else 0) ≠ 0)) =
        (List.range (2 * M + 1)).find?
          (fun d ↦ decide ((subsetConv (polyEmbed (R := ℂ) f)
            (polyEmbed (R := ℂ) g) Y).coeff d ≠ 0)) := by
      refine List.find?_congr fun d hd ↦ ?_
      have hdlt : d < 2 ^ (k + 1) := by have := List.mem_range.mp hd; omega
      simp only [hdlt, ↓reduceDIte]
      have hev := eval_rankedSubsetConvFFTQuery_polyEmbed (α := ℂ)
        (complexRootPow2_pow k) (complexTwoPowInv_mul k) h2M hf hg
        (Yates.maskIndex Y) ⟨d, hdlt⟩
      rw [Yates.maskSet_maskIndex] at hev
      dsimp only [prog, fTab, gTab]
      rw [hev]
    rw [hcongr]
  · intro oracle
    have hq := countQueries_rankedSubsetConvFFTQuery_le oracle n k
      (complexRootPow2 k) (((2 ^ (k + 1) : ℕ) : ℂ)⁻¹) fTab gTab
    have hk_le : k + 1 ≤ Nat.log 2 (2 * M + 1) + 2 := by dsimp only [k]; omega
    calc prog.countQueries oracle
        ≤ 12 * 2 ^ n * (n + 1) ^ 2 * 2 ^ (k + 1) * (k + 1) := hq
      _ ≤ 12 * 2 ^ n * (n + 1) ^ 2 * (8 * (M + 1)) * (Nat.log 2 (2 * M + 1) + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2k_le) hk_le
      _ = 96 * 2 ^ n * (n + 1) ^ 2 * (M + 1) * (Nat.log 2 (2 * M + 1) + 2) := by ring

end Papers.arxiv_2208_06847
