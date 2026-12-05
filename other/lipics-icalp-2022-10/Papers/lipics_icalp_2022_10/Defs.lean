/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalPapers Contributors
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Alrabiah, Eshan Chattopadhyay, Jesse
   Goodman, Xin Li, and João Ribeiro, "Low-Degree Polynomials Extract From Local Sources",
   lipics-icalp-2022-10, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2022.10. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Combinatorics.AffineDisperser.Li.AffineSource
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Dimension
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core definitions for extractors, local sources, local NOBF sources, and local subspaces

Formalizes the core objects of *"Low-Degree Polynomials Extract From Local Sources"*
(`lipics-icalp-2022-10`):

* `IsExtractor` and `IsDisperser` (Definition 1.1 and Remark 1.3),
* `DependsOn` and `IsLocalSource` (Definition 1.2),
* `IsBiasedLocalNOBFSource` and `IsLocalNOBFSource` (Definition 4.3 and Remark 4.4),
* `IsLocalDegreeNOBFSource` (Section 2.1.2),
* `IsLocalSubspace` and `IsLocalAffineSource` (Section 1.1.2 / Theorem 3),
* `InConvexHull` (convex combinations of distributions via `PMF.bind`), and
* `polyEval`, `evalZMod`, connecting `MvPolynomial (Fin n) (ZMod 2)` with `BitString n → Bool`.
-/

public section

namespace Papers.lipics_icalp_2022_10

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Cslib.AffineDisperser.Li
open Finset Module
open scoped ENNReal

/-! ### Extractors and Dispersers (Definition 1.1) -/

/-- An `ε`-extractor for a family `𝒳` of distributions on `BitString n` (`Definition 1.1`). -/
@[expose] def IsExtractor {n : ℕ} (ext : BitString n → Bool) (𝒳 : Set (PMF (BitString n)))
    (ε : ℝ) : Prop :=
  ∀ X ∈ 𝒳, |((X.map ext) true).toReal - (1 / 2 : ℝ)| ≤ ε

/-- A disperser for a family `𝒳` of distributions on `BitString n` (non-constant on every
source's support, `Remark 1.3`). -/
@[expose] def IsDisperser {n : ℕ} (disp : BitString n → Bool)
    (𝒳 : Set (PMF (BitString n))) : Prop :=
  ∀ X ∈ 𝒳, ¬∃ c : Bool, ∀ x ∈ X.support, disp x = c

theorem isExtractor_iff_abs {n : ℕ} {ext : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} {ε : ℝ} :
    IsExtractor ext 𝒳 ε ↔
      ∀ X ∈ 𝒳, |((X.map ext) true).toReal - (1 / 2 : ℝ)| ≤ ε := Iff.rfl

theorem isDisperser_iff {n : ℕ} {disp : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} :
    IsDisperser disp 𝒳 ↔
      ∀ X ∈ 𝒳, ¬∃ c : Bool, ∀ x ∈ X.support, disp x = c := Iff.rfl

theorem isExtractor_iff_dist_le {n : ℕ} {ext : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} {ε : ℝ} :
    IsExtractor ext 𝒳 ε ↔
      ∀ X ∈ 𝒳, dist (X.map ext) (PMF.uniformOfFintype Bool) ≤ ε := by
  simp only [IsExtractor, dist_uniformOfFintype_bool]

theorem isExtractor_mono {n : ℕ} {ext : BitString n → Bool}
    {𝒳 𝒳' : Set (PMF (BitString n))} {ε ε' : ℝ}
    (hsub : 𝒳' ⊆ 𝒳) (hε : ε ≤ ε') (h : IsExtractor ext 𝒳 ε) :
    IsExtractor ext 𝒳' ε' :=
  fun X hX => (h X (hsub hX)).trans hε

theorem isDisperser_iff_exists_ne {n : ℕ} {disp : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} :
    IsDisperser disp 𝒳 ↔
      ∀ X ∈ 𝒳, ∃ x ∈ X.support, ∃ y ∈ X.support, disp x ≠ disp y := by
  constructor
  · intro h X hX
    have hnc := h X hX
    push Not at hnc
    obtain ⟨x₀, hx₀⟩ := X.support_nonempty
    obtain ⟨y, hy, hne⟩ := hnc (disp x₀)
    exact ⟨x₀, hx₀, y, hy, Ne.symm hne⟩
  · rintro h X hX ⟨c, hc⟩
    obtain ⟨x, hx, y, hy, hne⟩ := h X hX
    exact hne ((hc x hx).trans (hc y hy).symm)

theorem isDisperser_of_isExtractor {n : ℕ} {ext : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} {ε : ℝ} (hε : ε < 1 / 2)
    (hext : IsExtractor ext 𝒳 ε) : IsDisperser ext 𝒳 := by
  rintro X hX ⟨c, hc⟩
  have hdist := isExtractor_iff_dist_le.mp hext X hX
  have hpure : X.map ext = PMF.pure c := by
    ext b
    rw [PMF.map_apply, PMF.pure_apply]
    by_cases hb : b = c
    · subst hb
      have htsum : (∑' a, if b = ext a then X a else 0) = ∑' a, X a := by
        refine tsum_congr fun a => ?_
        by_cases ha : a ∈ X.support
        · simp [hc a ha]
        · have hx0 : X a = 0 := (X.apply_eq_zero_iff a).mpr ha
          simp [hx0]
      simp only [ite_true]
      convert htsum.trans X.tsum_coe
    · have htsum : (∑' a, if b = ext a then X a else 0) = 0 := by
        rw [tsum_eq_zero_iff]
        intro a
        by_cases ha : a ∈ X.support
        · simp [hc a ha, hb]
        · have hx0 : X a = 0 := (X.apply_eq_zero_iff a).mpr ha
          simp [hx0]
      simp only [hb, ite_false]
      convert htsum
  rw [hpure, dist_uniformOfFintype_bool, PMF.pure_apply] at hdist
  cases c <;> simp at hdist <;> norm_num at hdist <;> linarith

/-! ### Convex Combinations -/

/-- `X` belongs to the finite convex hull of `𝒳` (`PMF.bind` mixture of members of `𝒳`). -/
@[expose] def InConvexHull {α : Type} (X : PMF α) (𝒳 : Set (PMF α)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (μ : PMF ι) (F : ι → PMF α),
    (∀ i ∈ μ.support, F i ∈ 𝒳) ∧ X = μ.bind F

theorem mem_inConvexHull {α : Type} {X : PMF α} {𝒳 : Set (PMF α)} (hX : X ∈ 𝒳) :
    InConvexHull X 𝒳 :=
  ⟨Unit, inferInstance, PMF.pure (), fun _ => X, fun _ _ => hX,
    (PMF.pure_bind () fun _ => X).symm⟩

theorem inConvexHull_mono {α : Type} {X : PMF α} {𝒳 𝒴 : Set (PMF α)}
    (hsub : 𝒳 ⊆ 𝒴) (hX : InConvexHull X 𝒳) : InConvexHull X 𝒴 := by
  rcases hX with ⟨ι, hfin, μ, F, hmem, hbind⟩
  exact ⟨ι, hfin, μ, F, fun i hi => hsub (hmem i hi), hbind⟩

/-- Convex combinations stack (Section 4.1). -/
theorem inConvexHull_bind {α β : Type} [Finite β] [Nonempty α] {μ : PMF β} {G : β → PMF α}
    {𝒳 : Set (PMF α)} (hG : ∀ b ∈ μ.support, InConvexHull (G b) 𝒳) :
    InConvexHull (μ.bind G) 𝒳 := by
  classical
  let : Fintype β := Fintype.ofFinite β
  have hG' : ∀ b : β, ∃ (ι : Type) (_ : Fintype ι) (ν : PMF ι) (F : ι → PMF α),
      (b ∈ μ.support → (∀ i ∈ ν.support, F i ∈ 𝒳) ∧ G b = ν.bind F) := by
    intro b
    by_cases hb : b ∈ μ.support
    · obtain ⟨ι, hfin, ν, F, hmem, hbind⟩ := hG b hb
      exact ⟨ι, hfin, ν, F, fun _ => ⟨hmem, hbind⟩⟩
    · exact ⟨Unit, inferInstance, PMF.pure (), fun _ => PMF.pure (Classical.arbitrary α),
        fun h => False.elim (hb h)⟩
  choose ι hfin ν F hspec using hG'
  let κ := Σ b : β, ι b
  let π : PMF κ := μ.bind fun b => (ν b).map fun i => ⟨b, i⟩
  refine ⟨κ, inferInstance, π, fun p => F p.1 p.2, ?_, ?_⟩
  · rintro ⟨b, i⟩ hp
    rw [PMF.mem_support_bind_iff] at hp
    obtain ⟨b', hb', hi⟩ := hp
    rw [PMF.mem_support_map_iff] at hi
    obtain ⟨i', hi', heq⟩ := hi
    cases heq
    exact (hspec _ hb').1 _ hi'
  · simp only [π, PMF.bind_bind]
    ext a
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_congr fun b => ?_
    by_cases hb : b ∈ μ.support
    · rw [PMF.bind_map, (hspec b hb).2]
      rfl
    · simp [(μ.apply_eq_zero_iff b).mpr hb]

theorem isExtractor_of_inConvexHull {n : ℕ} {ext : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} {ε δ : ℝ} {X : PMF (BitString n)} {Y : PMF (BitString n)}
    (hclose : dist X Y ≤ δ) (hY : InConvexHull Y 𝒳) (hext : IsExtractor ext 𝒳 ε) :
    |((X.map ext) true).toReal - (1 / 2 : ℝ)| ≤ ε + δ := by
  have h1 : dist (X.map ext) (Y.map ext) ≤ δ := (dist_map_le X Y ext).trans hclose
  rcases hY with ⟨ι, _, μ, F, hmem, rfl⟩
  have h2 : dist ((μ.bind F).map ext) (PMF.uniformOfFintype Bool) ≤ ε := by
    rw [PMF.map_bind]
    exact dist_bind_left_le_of_le μ (fun i => (F i).map ext) _ fun i hi =>
      isExtractor_iff_dist_le.mp hext (F i) (hmem i hi)
  rw [← dist_uniformOfFintype_bool]
  exact (dist_triangle (X.map ext) ((μ.bind F).map ext) _).trans
    ((add_le_add h1 h2).trans_eq (add_comm δ ε))

theorem isDisperser_of_inConvexHull {n : ℕ} {disp : BitString n → Bool}
    {𝒳 : Set (PMF (BitString n))} {X : PMF (BitString n)}
    (hX : InConvexHull X 𝒳) (hdisp : IsDisperser disp 𝒳) :
    ¬∃ c : Bool, ∀ x ∈ X.support, disp x = c := by
  rcases hX with ⟨ι, _, μ, F, hmem, rfl⟩
  obtain ⟨i, hi⟩ := μ.support_nonempty
  intro ⟨c, hc⟩
  exact hdisp (F i) (hmem i hi) ⟨c, fun x hx =>
    hc x ((PMF.mem_support_bind_iff μ F x).mpr ⟨i, hi, hx⟩)⟩

/-! ### Local Sources (Definition 1.2) -/

/-- `f : (α → Bool) → β` depends only on coordinates in `S : Finset α`. -/
@[expose] def DependsOn {α β : Type*} (f : (α → Bool) → β) (S : Finset α) : Prop :=
  ∀ x y : α → Bool, (∀ i ∈ S, x i = y i) → f x = f y

theorem dependsOn_mono {α β : Type*} {f : (α → Bool) → β} {S T : Finset α}
    (hST : S ⊆ T) (hf : DependsOn f S) : DependsOn f T :=
  fun x y h => hf x y fun i hi => h i (hST hi)

/-- `X : PMF (BitString n)` is a `d`-local source (`Definition 1.2`). -/
@[expose] def IsLocalSource {n : ℕ} (d : ℕ) (X : PMF (BitString n)) : Prop :=
  ∃ (m : ℕ) (g : BitString m → BitString n),
    X = (PMF.uniformOfFintype (BitString m)).map g ∧
    ∀ i : Fin n, ∃ S : Finset (Fin m), #S ≤ d ∧ DependsOn (fun y => g y i) S

theorem isLocalSource_mono {n : ℕ} {d d' : ℕ} (hdd : d ≤ d') {X : PMF (BitString n)}
    (hX : IsLocalSource d X) : IsLocalSource d' X := by
  rcases hX with ⟨m, g, rfl, hdep⟩
  exact ⟨m, g, rfl, fun i => let ⟨S, hS, h⟩ := hdep i; ⟨S, hS.trans hdd, h⟩⟩

theorem isLocalSource_pure {n : ℕ} (d : ℕ) (x : BitString n) :
    IsLocalSource d (PMF.pure x) := by
  refine ⟨0, fun _ => x, ?_, fun i => ⟨∅, by simp, fun _ _ _ => rfl⟩⟩
  exact (PMF.map_const (PMF.uniformOfFintype (BitString 0)) x).symm

/-! ### Local NOBF Sources (Definition 4.3, Remark 4.4, Section 2.1.2) -/

/-- A `(δ, k)`-biased `d`-local NOBF source (`Definition 4.3`). -/
@[expose] def IsBiasedLocalNOBFSource {n : ℕ} (δ : ℝ) (d k : ℕ)
    (X : PMF (BitString n)) : Prop :=
  ∃ (S : Finset (Fin n)) (p : S → PMF Bool) (g : (S → Bool) → BitString n),
    #S = k ∧
    (∀ i : S, |(p i true).toReal - (p i false).toReal| ≤ δ) ∧
    (∀ (y : S → Bool) (i : S), g y i.1 = y i) ∧
    (∀ j : Fin n, j ∉ S → ∃ T : Finset S, #T ≤ d ∧ DependsOn (fun y => g y j) T) ∧
    X = (PMF.pi p).map g

/-- A `d`-local NOBF source with `k` good bits (`Remark 4.4`). -/
@[expose] def IsLocalNOBFSource {n : ℕ} (d k : ℕ) (X : PMF (BitString n)) : Prop :=
  IsBiasedLocalNOBFSource 0 d k X

/-- A `d`-local degree-`≤ r` NOBF source with `k` good bits (Section 2.1.2). -/
@[expose] def IsLocalDegreeNOBFSource {n : ℕ} (d r k : ℕ)
    (X : PMF (BitString n)) : Prop :=
  ∃ (S : Finset (Fin n)) (g : (S → Bool) → BitString n),
    #S = k ∧
    (∀ (y : S → Bool) (i : S), g y i.1 = y i) ∧
    (∀ j : Fin n, j ∉ S →
      (∃ T : Finset S, #T ≤ d ∧ DependsOn (fun y => g y j) T) ∧
      (fun y : S → Bool => bitVal (ZMod 2) (g y j)) ∈ lowDegree (ZMod 2) S r) ∧
    X = (PMF.uniformOfFintype (S → Bool)).map g

theorem isBiasedLocalNOBFSource_mono {n : ℕ} {δ δ' : ℝ} {d d' k : ℕ}
    {X : PMF (BitString n)} (hδ : δ ≤ δ') (hd : d ≤ d')
    (hX : IsBiasedLocalNOBFSource δ d k X) :
    IsBiasedLocalNOBFSource δ' d' k X := by
  rcases hX with ⟨S, p, g, hSk, hp, hgood, hbad, rfl⟩
  exact ⟨S, p, g, hSk, fun i => (hp i).trans hδ, hgood, fun j hj =>
    let ⟨T, hT, hdep⟩ := hbad j hj; ⟨T, hT.trans hd, hdep⟩, rfl⟩

theorem isLocalNOBFSource_iff_uniform {n : ℕ} {d k : ℕ} {X : PMF (BitString n)} :
    IsLocalNOBFSource d k X ↔
      ∃ (S : Finset (Fin n)) (g : (S → Bool) → BitString n),
        #S = k ∧
        (∀ (y : S → Bool) (i : S), g y i.1 = y i) ∧
        (∀ j : Fin n, j ∉ S → ∃ T : Finset S, #T ≤ d ∧ DependsOn (fun y => g y j) T) ∧
        X = (PMF.uniformOfFintype (S → Bool)).map g := by
  constructor
  · rintro ⟨S, p, g, hSk, hp, hgood, hbad, rfl⟩
    refine ⟨S, g, hSk, hgood, hbad, ?_⟩
    have hpi : PMF.pi p = PMF.uniformOfFintype (S → Bool) := by
      rw [← PMF.pi_uniformOfFintype]
      congr 1
      funext i
      have h0 : (p i true).toReal = (p i false).toReal := sub_eq_zero.mp (abs_nonpos_iff.mp (hp i))
      have hsum : (p i true).toReal + (p i false).toReal = 1 := by
        have ht := (p i).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool] at ht
        have := congrArg ENNReal.toReal ht
        rwa [ENNReal.toReal_add ((p i).apply_ne_top _) ((p i).apply_ne_top _),
          ENNReal.toReal_one] at this
      ext b
      cases b <;>
        exact ENNReal.toReal_eq_toReal_iff' ((p i).apply_ne_top _) (by simp) |>.mp (by
          simp [uniformOfFintype_apply]; linarith)
    rw [hpi]
  · rintro ⟨S, g, hSk, hgood, hbad, rfl⟩
    refine ⟨S, fun _ => PMF.uniformOfFintype Bool, g, hSk, ?_, hgood, hbad, ?_⟩
    · intro i
      simp [PMF.uniformOfFintype_apply]
    · rw [PMF.pi_uniformOfFintype]

theorem isLocalNOBFSource_of_isLocalDegreeNOBFSource {n d r k : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalDegreeNOBFSource d r k X) : IsLocalNOBFSource d k X := by
  rw [isLocalNOBFSource_iff_uniform]
  rcases hX with ⟨S, g, hSk, hgood, hbad, rfl⟩
  exact ⟨S, g, hSk, hgood, fun j hj => (hbad j hj).1, rfl⟩

theorem isLocalNOBFSource_minEntropy_ge {n d k : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalNOBFSource d k X) : (k : ℝ) ≤ minEntropy X := by
  rw [isLocalNOBFSource_iff_uniform] at hX
  rcases hX with ⟨S, g, hSk, hgood, _, rfl⟩
  have hinj : Function.Injective g := by
    intro y₁ y₂ heq
    funext i
    have := congrFun heq i.1
    simpa only [hgood y₁ i, hgood y₂ i] using this
  refine le_trans ?_ (le_minEntropy_map_of_injOn _ (hinj.injOn) le_rfl)
  rw [minEntropy_uniformOfFintype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hSk,
    Nat.cast_pow, Nat.cast_ofNat, Real.logb_two_pow]

theorem isLocalSource_of_isLocalNOBFSource {n d k : ℕ} {X : PMF (BitString n)}
    (hd : 1 ≤ d) (hX : IsLocalNOBFSource d k X) : IsLocalSource d X := by
  rw [isLocalNOBFSource_iff_uniform] at hX
  rcases hX with ⟨S, g, _, hgood, hbad, rfl⟩
  classical
  let e : Fin (#S) ≃ S := (Finset.equivFin S).symm
  let g' : BitString (#S) → BitString n := fun y => g (y ∘ e.symm)
  let eqv : BitString (#S) ≃ (S → Bool) := Equiv.piCongrLeft' (fun _ => Bool) e
  have hmap_eq : (PMF.uniformOfFintype (BitString (#S))).map g' =
      (PMF.uniformOfFintype (S → Bool)).map g := by
    rw [← PMF.uniformOfFintype_map_equiv eqv, PMF.map_comp]
    rfl
  refine ⟨#S, g', hmap_eq.symm, fun i => ?_⟩
  · by_cases hi : i ∈ S
    · refine ⟨{e.symm ⟨i, hi⟩}, by simpa using hd, fun y₁ y₂ hy => ?_⟩
      change g (y₁ ∘ e.symm) i = g (y₂ ∘ e.symm) i
      rw [hgood _ ⟨i, hi⟩, hgood _ ⟨i, hi⟩]
      exact hy _ (Finset.mem_singleton_self _)
    · obtain ⟨T, hTd, hdep⟩ := hbad i hi
      refine ⟨T.image e.symm, Finset.card_image_le.trans hTd, fun y₁ y₂ hy => ?_⟩
      exact hdep _ _ fun j hj => hy (e.symm j) (Finset.mem_image_of_mem _ hj)

/-! ### Local Affine Subspaces and Sources (Theorem 3) -/

/-- `A` is a `d`-local affine subspace of dimension `k` in `BitString n` (Section 1.1.2). -/
@[expose] def IsLocalSubspace {n : ℕ} (d k : ℕ)
    (A : AffineSubspace Bool (BitString n)) : Prop :=
  (A : Set (BitString n)).Nonempty ∧
  ∃ v : Fin k → BitString n, LinearIndependent Bool v ∧
    Submodule.span Bool (Set.range v) = A.direction ∧
    ∀ i : Fin n, #{j : Fin k | v j i = true} ≤ d

/-- `X` is a `d`-local affine source of dimension `k` (Theorem 3). -/
@[expose] def IsLocalAffineSource {n : ℕ} (d k : ℕ) (X : PMF (BitString n)) : Prop :=
  ∃ (A : AffineSubspace Bool (BitString n)) (hA : (A : Set (BitString n)).Nonempty),
    IsLocalSubspace d k A ∧ X = uniformAffine A hA

theorem IsLocalSubspace.finrank_eq {n d k : ℕ} {A : AffineSubspace Bool (BitString n)}
    (hA : IsLocalSubspace d k A) : finrank Bool A.direction = k := by
  rcases hA with ⟨_, v, hli, hspan, _⟩
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]

theorem isAffineSource_of_isLocalAffineSource {n d k : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalAffineSource d k X) : IsAffineSource X k := by
  rcases hX with ⟨A, hA, hsub, rfl⟩
  exact ⟨A, hA, hsub.finrank_eq, rfl⟩

theorem isLocalSource_of_isLocalAffineSource {n d k : ℕ} {X : PMF (BitString n)}
    (hX : IsLocalAffineSource d k X) : IsLocalSource d X := by
  classical
  rcases hX with ⟨A, ⟨x₀, hx₀⟩, ⟨_, v, hli, hspan, hloc⟩, rfl⟩
  let g : BitString k → BitString n := fun y => x₀ + ∑ j : Fin k, if y j then v j else 0
  have hS_univ : (A : Set (BitString n)).Nonempty := ⟨x₀, hx₀⟩
  have hcardA : (Set.toFinite (A : Set (BitString n))).toFinset.card = 2 ^ k := by
    rw [card_affineSubspace_toFinset A hS_univ, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hg_mem : ∀ y : BitString k, g y ∈ A := by
    intro y
    have hsum_mem : (∑ j : Fin k, if y j then v j else 0) ∈ A.direction := by
      rw [← hspan]
      refine Submodule.sum_mem _ fun j _ => ?_
      split_ifs
      · exact Submodule.subset_span ⟨j, rfl⟩
      · exact (Submodule.span Bool (Set.range v)).zero_mem
    have := AffineSubspace.vadd_mem_of_mem_direction hsum_mem hx₀
    simpa only [vadd_eq_add, add_comm _ x₀] using this
  have hg_inj : Function.Injective g := by
    intro y₁ y₂ heq
    have hdiff : (∑ j : Fin k, (if y₁ j then v j else 0) -
        ∑ j : Fin k, (if y₂ j then v j else 0)) = 0 := by
      have : x₀ + ∑ j : Fin k, (if y₁ j then v j else 0) =
          x₀ + ∑ j : Fin k, (if y₂ j then v j else 0) := heq
      rw [add_left_cancel_iff] at this
      rw [this, sub_self]
    have hbool (y₁ y₂ w : Bool) :
        (if y₁ = true then w else (0 : Bool)) - (if y₂ = true then w else (0 : Bool)) =
          (y₁ != y₂) * w := by
      cases y₁ <;> cases y₂ <;> cases w <;> decide
    have hlin : ∑ j : Fin k, (y₁ j != y₂ j) • v j = 0 := by
      rw [← hdiff]
      funext i
      rw [Finset.sum_apply, Pi.sub_apply, Finset.sum_apply, Finset.sum_apply,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, ← hbool (y₁ j) (y₂ j) (v j i)]
      cases y₁ j <;> cases y₂ j <;> rfl
    have hcoeff := linearIndependent_iff.mp hli
      (Finsupp.onFinset Finset.univ (fun j => y₁ j != y₂ j) (fun _ _ => Finset.mem_univ _))
      (by simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hlin)
    funext j
    have hj := congrFun (congrArg DFunLike.coe hcoeff) j
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply] at hj
    cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp_all
  have hfinrank : finrank Bool A.direction = k := by
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hmap : uniformAffine A hS_univ = (PMF.uniformOfFintype (BitString k)).map g := by
    ext x
    by_cases hx : x ∈ A
    · have hsurj : ∃ y : BitString k, g y = x := by
        let Sfin := (Set.toFinite (A : Set (BitString n))).toFinset
        have himg_sub : Finset.univ.image g ⊆ Sfin := by
          rintro z hz
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
          exact (Set.Finite.mem_toFinset _).mpr (hg_mem y)
        have hcard_eq : (Finset.univ.image g).card = Sfin.card := by
          rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, hcardA]
        have himg_eq := Finset.eq_of_subset_of_card_le himg_sub hcard_eq.ge
        have hxfin : x ∈ Finset.univ.image g := himg_eq ▸ (Set.Finite.mem_toFinset _).mpr hx
        obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hxfin
        exact ⟨y, hy⟩
      obtain ⟨y₀, hy₀⟩ := hsurj
      rw [uniformAffine_apply]
      simp only [hx, ite_true, PMF.map_apply]
      rw [tsum_eq_single y₀]
      · simp [hy₀, PMF.uniformOfFintype_apply, hfinrank]
      · intro y hy
        have hne : x ≠ g y := fun h => hy (hg_inj (hy₀.trans h)).symm
        simp [hne]
    · have hnot : ∀ y, g y ≠ x := fun y h => hx (h ▸ hg_mem y)
      rw [uniformAffine_apply]
      simp only [hx, ite_false, PMF.map_apply, tsum_fintype]
      symm
      exact Finset.sum_eq_zero fun y _ => by simp [(hnot y).symm]
  refine ⟨k, g, hmap, fun i => ⟨Finset.univ.filter (fun j : Fin k => v j i = true), hloc i, ?_⟩⟩
  intro y₁ y₂ hy
  simp only [g, Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hv : v j i = true
  · have hj := hy j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩)
    rw [hj]
  · have hvf : v j i = false := Bool.eq_false_iff.mpr hv
    cases y₁ j <;> cases y₂ j <;> simp [hvf] <;> rfl

/-! ### Polynomial Evaluation Bridge over `ZMod 2` -/

/-- Evaluate a `MvPolynomial (Fin n) (ZMod 2)` on a bitstring `x : BitString n` into `ZMod 2`. -/
@[expose] noncomputable def evalZMod {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) : ZMod 2 :=
  MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) f

/-- Evaluate a `MvPolynomial (Fin n) (ZMod 2)` on a bitstring `x : BitString n` into `Bool`. -/
@[expose] noncomputable def polyEval {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) : Bool :=
  decide (evalZMod f x = 1)

theorem evalZMod_eq_eval {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod f x = MvPolynomial.eval (fun i => bitVal (ZMod 2) (x i)) f := rfl

@[simp] theorem evalZMod_C {n : ℕ} (c : ZMod 2) (x : BitString n) :
    evalZMod (MvPolynomial.C c) x = c := by
  simp [evalZMod]

@[simp] theorem evalZMod_X {n : ℕ} (i : Fin n) (x : BitString n) :
    evalZMod (MvPolynomial.X i) x = bitVal (ZMod 2) (x i) := by
  simp [evalZMod]

@[simp] theorem evalZMod_add {n : ℕ} (f g : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod (f + g) x = evalZMod f x + evalZMod g x := by
  simp [evalZMod]

@[simp] theorem evalZMod_sub {n : ℕ} (f g : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod (f - g) x = evalZMod f x - evalZMod g x := by
  simp [evalZMod]

@[simp] theorem evalZMod_mul {n : ℕ} (f g : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    evalZMod (f * g) x = evalZMod f x * evalZMod g x := by
  simp [evalZMod]

@[simp] theorem evalZMod_zero {n : ℕ} (x : BitString n) :
    evalZMod (0 : MvPolynomial (Fin n) (ZMod 2)) x = 0 := by
  simp [evalZMod]

@[simp] theorem evalZMod_one {n : ℕ} (x : BitString n) :
    evalZMod (1 : MvPolynomial (Fin n) (ZMod 2)) x = 1 := by
  simp [evalZMod]

theorem polyEval_eq_decide {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    polyEval f x = decide (evalZMod f x = 1) := rfl

private theorem zmod_two_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem bitVal_polyEval {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    bitVal (ZMod 2) (polyEval f x) = evalZMod f x := by
  simp only [polyEval, bitVal]
  rcases zmod_two_eq_zero_or_one (evalZMod f x) with h | h <;> simp [h]

theorem polyEval_eq_true_iff {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    polyEval f x = true ↔ evalZMod f x = 1 := by
  simp [polyEval]

theorem polyEval_eq_false_iff {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    polyEval f x = false ↔ evalZMod f x = 0 := by
  simp only [polyEval, decide_eq_false_iff_not]
  rcases zmod_two_eq_zero_or_one (evalZMod f x) with h | h <;> simp [h]

private theorem aeval_bitVal_apply {n : ℕ} (f : MvPolynomial (Fin n) (ZMod 2))
    (x : BitString n) :
    MvPolynomial.aeval (fun i (y : BitString n) => bitVal (ZMod 2) (y i)) f x = evalZMod f x := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [evalZMod]
  | add p q hp hq => simp [evalZMod, hp, hq]
  | mul_X p i hp => simp [evalZMod, hp]

theorem evalZMod_mem_lowDegree {n r : ℕ} {f : MvPolynomial (Fin n) (ZMod 2)}
    (hf : f.totalDegree ≤ r) :
    evalZMod f ∈ lowDegree (ZMod 2) (Fin n) r := by
  rw [lowDegree_eq_map_restrictTotalDegree]
  refine ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hf, ?_⟩
  funext x
  exact aeval_bitVal_apply f x

theorem exists_mvPolynomial_of_mem_lowDegree {n r : ℕ} {g : BitString n → ZMod 2}
    (hg : g ∈ lowDegree (ZMod 2) (Fin n) r) :
    ∃ f : MvPolynomial (Fin n) (ZMod 2), f.totalDegree ≤ r ∧ evalZMod f = g := by
  rw [lowDegree_eq_map_restrictTotalDegree] at hg
  obtain ⟨f, hf, rfl⟩ := hg
  exact ⟨f, (MvPolynomial.mem_restrictTotalDegree _ _ _).mp hf,
    funext fun x => (aeval_bitVal_apply f x).symm⟩

/-- The sum of nonlinear degrees (`totalDegree > 1`) of a finite family of polynomials. -/
@[expose] noncomputable def nonlinearDegree {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  ∑ i with 1 < (F i).totalDegree, (F i).totalDegree

/-- Total cumulative degree of a finite family of polynomials. -/
@[expose] noncomputable def cumulativeDegree {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) : ℕ :=
  ∑ i, (F i).totalDegree

theorem nonlinearDegree_eq_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) :
    nonlinearDegree F = ∑ i with 1 < (F i).totalDegree, (F i).totalDegree := rfl

theorem cumulativeDegree_eq_sum {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) :
    cumulativeDegree F = ∑ i, (F i).totalDegree := rfl

theorem nonlinearDegree_le_cumulativeDegree {n : ℕ} {ι : Type*} [Fintype ι]
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) :
    nonlinearDegree F ≤ cumulativeDegree F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- Common Boolean solutions to a system `F` of `𝔽₂`-polynomials. -/
@[expose] def IsCommonSolution {n : ℕ} {ι : Type*}
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) : Prop :=
  ∀ i, evalZMod (F i) x = 0

theorem isCommonSolution_iff {n : ℕ} {ι : Type*}
    (F : ι → MvPolynomial (Fin n) (ZMod 2)) (x : BitString n) :
    IsCommonSolution F x ↔ ∀ i, evalZMod (F i) x = 0 := Iff.rfl

/-- Hamming weight of a bitstring. -/
@[expose] def hammingWeight {n : ℕ} (x : BitString n) : ℕ :=
  #{i : Fin n | x i = true}

theorem hammingWeight_eq_card {n : ℕ} (x : BitString n) :
    hammingWeight x = #{i : Fin n | x i = true} := rfl

theorem hammingWeight_zero {n : ℕ} : hammingWeight (0 : BitString n) = 0 := by
  simp [hammingWeight]

theorem hammingWeight_pos_iff {n : ℕ} {x : BitString n} :
    0 < hammingWeight x ↔ x ≠ 0 := by
  simp only [hammingWeight, Finset.card_pos, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and, ne_eq, funext_iff, Pi.zero_apply, not_forall]
  constructor
  · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  · rintro ⟨i, hi⟩; exact ⟨i, Bool.eq_true_of_not_eq_false hi⟩

theorem hammingWeight_add_le {n : ℕ} (x y : BitString n) :
    hammingWeight (x + y) ≤ hammingWeight x + hammingWeight y := by
  have hsub : ({i : Fin n | (x + y) i = true} : Finset (Fin n)) ⊆
      ({i : Fin n | x i = true} : Finset (Fin n)) ∪
        ({i : Fin n | y i = true} : Finset (Fin n)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Bool.add_eq_xor] at hi
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hx : x i <;> cases hy : y i <;> simp_all
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

end Papers.lipics_icalp_2022_10
